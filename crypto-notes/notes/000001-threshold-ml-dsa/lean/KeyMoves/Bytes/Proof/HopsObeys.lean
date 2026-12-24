import KeyMoves.Bytes.Proof.HopsGames

/-! # Code that asks for no coins of a slot while all strings in the table differ -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
open GyreHelped.Links.Kem (Ask)

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} (Safe : Q → Prop) (Ok : (x : Q) → R x → Prop)
/-- On answers that meet `Ok` each call is safe, and the result meets `post`. -/
def Obeys : Prog Q R α → (α → Prop) → Prop
  | .ret a, post => post a
  | .draw _ k, post => ∀ b, Obeys (k b) post
  | .ask c k, post => Safe c ∧ ∀ v, Ok c v → Obeys (k v) post
variable {Safe Ok}
theorem Obeys.bind {p : Prog Q R α} {f : α → Prog Q R β} {mid post} (h : Obeys Safe Ok p mid) (hf : ∀ a, mid a → Obeys Safe Ok (f a) post) :
    Obeys Safe Ok (p.bind f) post := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask c k ih => exact ⟨h.1, fun v hv => ih v (h.2 v hv)⟩
theorem Obeys.serve {h : (x : Q') → σ → Prog Q R (R' x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Obeys Safe Ok (h x s) fun r => I r.2) (A : Prog Q' R' α)
    {s} (hs : I s) : Obeys Safe Ok (A.serve h s) fun _ => True := by
  induction A generalizing s with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact (hh x s hs).bind fun r hr => ih r.1 hr
end

variable {T : Sorts} {F : Frame T} {α τ : Type} (G : Tbl F)
def look (o : Ora T) : Option (Fin (2 ^ F.bits)) := G (.inr (.inl o))
/-- The strings that code forms on a table. -/
def strV (o : Ora T) : ℕ := ((look G o).map Fin.val).getD 0
def prfV (k : Key (On T)) (w : Word (On T)) : Key (On T) := .own (strV G (.prf (bits k) (strV G (.hash w))))
def halvesV (s : Key (On T)) (v : Invite (On T)) (nc : Nonce) (i j : Role) (ct : Ct (On T)) : Key (On T) × Key (On T) :=
  (prfV G s (.half v nc i j ct), prfV G s (.tagKey v nc i j ct))
def sentV (v : Invite (On T)) (nc : Nonce) (a : Leaf (On T)) : Leaf (On T) :=
  { a with ek := (((v.side a.dst.new).line a.dst.index).getD (0, 0)).1, half := .own (strV G (.key false (bits a.half) nc a.src a.dst))
           tagKey := .own (strV G (.key true (bits a.tagKey) nc a.src a.dst)) }
variable (keys : Keys F) (coins : F.Slot → F.suite.Coins) (links : Links F)
def openV (q : Fin F.n) (c : Ct (On T)) : Key (On T) := .own (F.suite.secretBits (F.suite.dec (keys q).2 (bits c.secret)))
/-- The digest is that of a word, and a leaf that it disputes does not open at `q`. -/
def Fair (q d : ℕ) : Prop := ∃ w, (look G (.hash w)).map Fin.val = some d ∧ ∀ v nc x, w = .dispute v nc x → ∀ h : q < F.n,
  let y := halvesV G (openV keys ⟨q, h⟩ x.ct) v nc x.src x.dst x.ct; sentV G v nc { x with half := y.1, tagKey := y.2 } ≠ x
def Safe : Call F → Prop | .sign q d => Fair G keys q d | .opens _ => False | _ => True
def Ok : (c : Call F) → c.Ans → Prop
  | .str o, v => look G o = some v
  | .kem a, v => v = kemOf keys coins a
  | .check vk d _, b => b = true → ∀ q < F.n, (pub keys links).vk q = vk → Fair G keys q d
  | _, _ => True
def mark (F : Frame T) : (z : @Table T) → Table.Val F z → ℕ ⊕ @Table T | .inr (.inl _), v => .inl v.val | z, _ => .inr z
/-- Two strings in the table are equal. -/
def Clash : Prop := ∃ z z' v v', z ≠ z' ∧ G z = some v ∧ G z' = some v' ∧ mark F z v = mark F z' v'
def Within (G' : Tbl F) : Prop := ∀ z v, G z = some v → G' z = some v

variable {G} {P : Public} {strict : Bool} {opens : F.Slot → Option F.suite.Coins}
theorem ro_keeps {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {G : Common.Tab V} {z r} (h : r ∈ (ro ν z G).support) :
    (∀ y v, G y = some v → r.2 y = some v) ∧ r.2 z = some r.1 := by
  obtain ⟨a, b⟩ := mem_ro _ h
  refine ⟨fun y v e => ?_, by rw [a, update_self]⟩
  rw [a]; by_cases hy : y = z
  · subst hy; rw [update_self, b v e]
  · rwa [update_of_ne hy]
theorem ro_within {z r} (h : r ∈ (ro (Table.law F) z G).support) : Within G r.2 ∧ r.2 z = some r.1 := ro_keeps h
theorem answers_within {kem sign} {c : Call F} {u : Sigs × Tbl F × τ} {r} (h : r ∈ (answers P strict opens kem sign c u).support) : Within u.2.1 r.2.2.1 := by
  cases c <;> simp only [answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff] at h
  case opens | check => exact h ▸ fun _ _ => id
  case kem | sign => obtain ⟨_, -, rfl⟩ := h; exact fun _ _ => id
  all_goals obtain ⟨_, h, rfl⟩ := h; exact (ro_within h).1
theorem Clash.mono {G' : Tbl F} (h : Clash G) (w : Within G G') : Clash G' := let ⟨z, z', v, v', a, b, c, d⟩ := h; ⟨z, z', v, v', a, w _ _ b, w _ _ c, d⟩
theorem plain_ok {c : Call F} {u r} (h : r ∈ (plain keys coins links true opens c u).support) (w : Within r.2.2.1 G) (f : ∀ y ∈ u.1.1, Fair G keys y.1 y.2)
    (s : Safe G keys c) : Ok G keys coins links c r.1 ∧ ∀ y ∈ r.2.1.1, Fair G keys y.1 y.2 := by
  cases c <;> simp only [plain, answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, exists_eq_left] at h
  case opens => exact s.elim
  case kem => exact h ▸ ⟨rfl, f⟩
  case check vk d σ =>
    subst h
    refine ⟨fun b q hq e => f (q, d) (by_contra fun n => ?_), f⟩
    simp only [Bool.not_true, Bool.false_or, Bool.and_eq_true, List.isEmpty_iff, forged, List.map_eq_nil_iff, List.filter_eq_nil_iff] at b
    exact b.2 q (List.mem_range.2 hq) (decide_eq_true ⟨b.1, e, n⟩)
  case sign => obtain ⟨_, -, rfl⟩ := h; exact ⟨trivial, List.forall_mem_cons.2 ⟨s, f⟩⟩
  case str => obtain ⟨_, h, rfl⟩ := h; exact ⟨w _ _ (ro_within h).2, f⟩
  all_goals obtain ⟨_, -, rfl⟩ := h; exact ⟨trivial, f⟩
theorem opens_run (opens') (p : Prog (Call F) Call.Ans Prop) (u : Sigs × Tbl F × Unit) (h : ∀ G, Within u.2.1 G → ¬ Clash G →
      (∀ y ∈ u.1.1, Fair G keys y.1 y.2) ∧ Obeys (Safe G keys) (Ok G keys coins links) p fun _ => True) :
    mean (lawWith (plain keys coins links true opens) p u) (fun r => ind (r.1 ∧ ¬ Clash r.2.2.1)) ≤
      mean (lawWith (plain keys coins links true opens') p u) fun r => ind r.1 := by
  induction p generalizing u with
  | ret a => simp only [lawWith, mean_pure]; exact ind_mono And.left
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b u fun G w n => ⟨(h G w n).1, (h G w n).2 b⟩
  | ask c k ih =>
    by_cases e : Clash u.2.1
    · refine (mean_le _ fun r hr => (ind_neg fun b => b.2 ?_).le).trans zero_le
      exact lawWith_inv (h := plain keys coins links true opens) (Inv := fun u => Clash u.2.1) (fun _ _ a _ b => a.mono (answers_within b)) _ e r hr
    have same : plain keys coins links true opens' c u = plain keys coins links true opens c u := by
      cases c
      case opens => exact (h _ (fun _ _ => id) e).2.1.elim
      all_goals rfl
    simp only [lawWith, mean_bind, same]
    refine mean_mono _ fun r hr => ih r.1 r.2 fun G w n => ?_
    obtain ⟨a, b, d⟩ := h G (fun z v e => w z v (answers_within hr z v e)) n
    obtain ⟨x, y⟩ := plain_ok keys coins links hr w a b
    exact ⟨y, d _ x⟩

theorem mark_rare (x z : @Table T) (w : Table.Val F z) (h : x ≠ z) : mean (Table.law F x) (fun v => ind (mark F x v = mark F z w)) ≤ (2 ^ F.bits : ℝ≥0∞)⁻¹ := by
  have other {x : @Table T} (h : x ≠ z) : .inr x ≠ mark F z w := by rcases z with z | z | z <;> simp [mark, h]
  rcases x with x | o | x
  · exact (mean_le _ fun _ _ => (ind_neg (other h)).le).trans zero_le
  · have := mean_unif_set {v : Fin (2 ^ F.bits) | .inl v.val = mark F z w} 1
      (Set.encard_le_one_iff.2 fun a b ha hb => Fin.ext (Sum.inl.inj (Eq.trans ha (Eq.symm hb))))
    rw [Fintype.card_fin, Nat.cast_one, one_div, Nat.cast_pow, Nat.cast_ofNat] at this
    exact this
  · exact (mean_le _ fun _ _ => (ind_neg (other h)).le).trans zero_le
theorem clash_le {p : Prog (Call F) Call.Ans α} {n : ℕ} (hp : p.Calls Call.isOracle n) :
    mean (lawWith (plain keys coins links strict opens) p (start F)) (fun r => ind (Clash r.2.2.1)) ≤ n * (n * (2 ^ F.bits : ℝ≥0∞)⁻¹) := by
  have one (z : @Table T) (G : Tbl F) {m : ℕ} (l : 1 ≤ m) (i : Tab.size G + m ≤ n) :
      mean (ro (Table.law F) z G) (fun r => ind (Clash r.2)) ≤ ind (Clash G) + n * (2 ^ F.bits : ℝ≥0∞)⁻¹ := by
    have l' : 1 ≤ n := l.trans (by exact_mod_cast le_add_self.trans i)
    have := ro_birthday (Table.law F) (mark F) mark_rare (call z) (n := 1) (s₀ := n - 1) (Prog.Calls.call_one z).law G (by
      rw [← ENat.add_le_add_iff_right (ENat.natCast_ne_top 1), ← Nat.cast_add, Nat.sub_add_cancel l']
      exact le_trans (by gcongr) i)
    rwa [lawWith_call, Nat.cast_one, one_mul, ← Nat.cast_add_one, Nat.sub_add_cancel l'] at this
  have size (z : @Table T) (G : Tbl F) {m : ℕ} (l : 1 ≤ m) (i : Tab.size G + m ≤ n) {r} (hr : r ∈ (ro (Table.law F) z G).support) :
      Tab.size r.2 + (m - 1 : ℕ) ≤ n := by
    refine le_trans (add_le_add_left (ro_size _ hr) _) ?_
    rwa [add_assoc, ← Nat.cast_one, ← Nat.cast_add, Nat.add_sub_cancel' l]
  refine (mean_lawWith_le_calls (h := plain keys coins links strict opens) (Ψ := fun u => ind (Clash u.2.1)) (Inv := fun m u => Tab.size u.2.1 + m ≤ n) (fun c u m l i r hr => ?_)
    (fun c u m l i => ?_) hp.law hp.law (by simp [start, Tab.size, Tab.dom])).trans (by rw [ind_neg (fun ⟨_, _, _, _, _, e, _⟩ => nomatch e), zero_add])
  · cases c <;> simp only [plain, answers, PMF.mem_support_map_iff, PMF.mem_support_pure_iff, exists_eq_left] at hr
    case opens | check => exact hr ▸ i
    case kem => exact hr ▸ le_trans (by gcongr; exact Nat.sub_le ..) i
    case sign => obtain ⟨_, -, rfl⟩ := hr; exact i
    all_goals obtain ⟨_, h, rfl⟩ := hr; exact size _ _ l i h
  · cases c <;> simp only [plain, answers, mean_map, mean_pure, mean_const, le_self_add]
    all_goals simpa [Call.isOracle] using one _ _ l i

end KeyMoves.Bytes
