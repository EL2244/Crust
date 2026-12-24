import Rime.Proof.Costs.AskStep
import Rime.Proof.Costs.KeyBase
import Rime.Proof.Costs.OneSpec
open Common.Hop
noncomputable section
namespace Rime.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Keygen Rime.Keygen.Shape
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {cost : T.Req → ℕ}
def Lone (s : Up T) : Prop := (∀ z ∈ s.signers, z.isRight) ∧ ∀ n, s.insts[n]?.map (·.1) = some G.W.h → s.mine = some n
def due (l : List (Party G × Option (Run G))) : ℕ := (l.map fun x => stage x.2).sum + 5 * (G.W.qRun - l.length)
theorem due_set {l : List (Party G × Option (Run G))} {m i a o} (e : l[m]? = some (i, some a)) (h : stage o < stage (some a)) :
    due (l.set m (i, o)) + 1 ≤ due l := by
  have : ((l.set m (i, o)).map fun x => stage x.2).sum + stage (some a) = (l.map fun x => stage x.2).sum + stage o := by
    induction l generalizing m with
    | nil => cases e
    | cons z l ih =>
      cases m with
      | zero => cases e; simp; omega
      | succ m => have := ih e; simp only [List.set_cons_succ, List.map_cons, List.sum_cons]; omega
  simp only [due, List.length_set]; omega
theorem lone_recover {s : Up T} (h : Lone s) (p i r) : Gives (fun s' => Lone s' ∧ s'.insts = s.insts) (Keygen.recover p i s r) := by
  refine gives_any fun b => gives_any fun o => ?_
  cases o
  · show Gives _ (keep _ >>= _)
    rw [keep, if_neg fun ⟨n, u, v⟩ => v (h.2 n u)]
    exact gives_bind (P := fun _ => False) gives_quit fun _ u => u.elim
  · exact gives_pure ⟨⟨fun z e => (List.mem_append.1 e).elim (h.1 z) fun e => by rw [List.mem_singleton.1 e]; rfl, h.2⟩, rfl⟩
def extra (G : Setting) {T : Signer G} : Call T → ℕ
  | .recover .. => (69 * G.width + 22) * width G | .away .. => 7 * width G | _ => 0
theorem price_pure {x : Call T} {s : Up T} {y} (e : serve C' ld 0 x s = pure y) : price C' ld 0 cost x s = 0 := if_pos ⟨y, e⟩
theorem price_le (x : Call T) (s : Up T) : price C' ld 0 cost x s ≤ match x with
    | .request n _ y => if ∃ z, s.signers[n]? = some (.inl z) then cost y else 0
    | .away .. => 7 * width G | .recover .. => (69 * G.width + 22) * width G | _ => keyed G := by
  unfold price; split_ifs
  exacts [Nat.zero_le _, by cases x <;> exact le_rfl]
theorem lone_serve (hR : G.W.qG ≤ 1) (x : Call T) (o : ¬ x.isOra) {s : Up T} (h : Lone s) : Leaves (fun y => Lone y.2 ∧
    due y.2.insts * keyed G + price C' ld 0 cost x s ≤ due s.insts * keyed G + extra G x) (serve C' ld 0 x s) := by
  have same {y} (e : serve C' ld 0 x s = pure (y, s)) : Leaves (fun y => Lone y.2 ∧
      due y.2.insts * keyed G + price C' ld 0 cost x s ≤ due s.insts * keyed G + extra G x) (serve C' ld 0 x s) := by
    rw [price_pure e, e]; exact ⟨h, by dsimp only; omega⟩
  have paid {l : List (Party G × Option (Run G))} (u : due l + 1 ≤ due s.insts) (v : price C' ld 0 cost x s ≤ keyed G) :
      due l * keyed G + price C' ld 0 cost x s ≤ due s.insts * keyed G + extra G x := by
    have := Nat.mul_le_mul_right (keyed G) u; rw [Nat.add_mul] at this; omega
  cases x with
  | ora z => exact absurd rfl o
  | name p =>
    rw [price_pure (x := .name p) (y := _) rfl, serve]
    split_ifs
    · exact And.intro h (Nat.add_le_add_left (Nat.zero_le _) (due s.insts * keyed G))
    · exact And.intro h (Nat.add_le_add_left (Nat.zero_le _) (due s.insts * keyed G))
  | start i =>
    cases e : s.params with
    | none => exact same (by simp only [serve, e]; rfl)
    | some p =>
      by_cases c : Honest i ∧ s.insts.length < G.W.qRun ∧ (i = G.W.h → s.insts.countP (·.1 = i) < G.W.qG)
      swap; · exact same (by simp only [serve, e, if_neg c]; rfl)
      have v := price_le (C' := C') (ld := ld) (cost := cost) (.start i) s
      generalize price C' ld 0 cost (.start i) s = k at v paid ⊢
      simp only [serve, e, if_pos c]
      refine leaves_map _ fun y => ⟨⟨h.1, fun n u => ?_⟩, paid ?_ v⟩
      · dsimp only at u ⊢
        by_cases d : i = G.W.h
        · have z : s.insts.countP (·.1 = i) = 0 := by have := c.2.2 d; omega
          rw [if_pos ⟨d, z⟩]
          by_cases l : n < s.insts.length
          · rw [List.getElem?_append_left l, List.getElem?_eq_getElem l] at u
            exact absurd (by simpa [d] using u) (List.countP_eq_zero.1 z _ (List.getElem_mem l))
          · obtain ⟨w, u, -⟩ := Option.map_eq_some_iff.1 u
            have := (List.getElem?_eq_some_iff.1 u).1; simp at this; congr 1; omega
        · rw [if_neg fun a => d a.1]
          by_cases l : n < s.insts.length
          · rw [List.getElem?_append_left l] at u; exact h.2 n u
          · rw [List.getElem?_append_right (by omega)] at u
            obtain ⟨w, u, v⟩ := Option.map_eq_some_iff.1 u
            rw [List.mem_singleton.1 (List.mem_of_getElem? u)] at v; exact absurd v d
      · have := c.2.1; have : stage (y.map (Run.one (G := G) 0 0)) ≤ 4 := by cases y <;> simp [stage]
        simp only [due, List.map_append, List.sum_append, List.length_append]; simp; omega
  | step m r =>
    by_cases c : ∃ p i a, s.params = some p ∧ s.insts[m]? = some (i, some a)
    swap
    · refine same (y := none) ?_
      rw [serve]; split
      · rename_i p i a e e'; exact absurd ⟨p, i, a, e, e'⟩ c
      · rfl
    obtain ⟨p, i, a, e, e'⟩ := c
    have v := price_le (C' := C') (ld := ld) (cost := cost) (.step m r) s
    generalize price C' ld 0 cost (.step m r) s = k at v paid ⊢
    simp only [serve, e, e']
    refine leaves_bind (next_step s a r) fun y u => leaves_map _ fun _ => ⟨⟨h.1, fun n w => h.2 n ?_⟩, paid (due_set e' ?_) v⟩
    · dsimp only at w
      rw [← List.getElem?_map, List.map_set] at w; rw [← List.getElem?_map, ← w]
      by_cases d : m = n
      · subst d; rw [List.getElem?_set_self (by simpa using (List.getElem?_eq_some_iff.1 e').1), List.getElem?_map, e']; rfl
      · rw [List.getElem?_set_ne d]
    · cases y
      · cases a <;> simp [stage]
      · exact u _ rfl
  | recover i r =>
    have v := price_le (C' := C') (ld := ld) (cost := cost) (.recover i r) s
    generalize price C' ld 0 cost (.recover i r) s = k at v ⊢
    rw [serve]; split
    · split_ifs
      · refine leaves_bind (lone_recover h _ i r) fun y u => leaves_map _ fun _ => ?_
        cases y
        · exact ⟨h, Nat.add_le_add_left v _⟩
        · exact ⟨(u _ rfl).1, by rw [← (u _ rfl).2]; exact Nat.add_le_add_left v _⟩
      · exact ⟨h, Nat.add_le_add_left v _⟩
    · exact ⟨h, Nat.add_le_add_left v _⟩
  | request n l y =>
    have v := price_le (C' := C') (ld := ld) (cost := cost) (.request n l y) s
    dsimp only at v
    rw [if_neg fun ⟨z, u⟩ => by cases h.1 _ (List.mem_of_getElem? u)] at v
    generalize price C' ld 0 cost (.request n l y) s = k at v ⊢
    rw [serve]; split
    · exact leaves_map _ fun _ => ⟨h, Nat.add_le_add_left v _⟩
    · exact leaves_map _ fun _ => ⟨h, Nat.add_le_add_left v _⟩
    · exact ⟨h, Nat.add_le_add_left v _⟩
  | away i y =>
    have v := price_le (C' := C') (ld := ld) (cost := cost) (.away i y) s
    generalize price C' ld 0 cost (.away i y) s = k at v ⊢
    rw [serve]; split_ifs
    · exact leaves_map _ fun _ => ⟨h, Nat.add_le_add_left v _⟩
    · exact ⟨h, Nat.add_le_add_left v _⟩
theorem price_due (x : Call T) (o : ¬ x.isOra) {s : Up T} (h : Lone s) :
    price C' ld 0 cost x s ≤ due s.insts * keyed G + extra G x := by
  have v := price_le (C' := C') (ld := ld) (cost := cost) x s
  have pos (u : 1 ≤ due s.insts) : keyed G ≤ due s.insts * keyed G + extra G x := (Nat.le_mul_of_pos_left _ u).trans (Nat.le_add_right ..)
  cases x with
  | ora z => exact absurd rfl o
  | name p => rw [price_pure (y := _) rfl]; exact Nat.zero_le _
  | start i =>
    by_cases c : s.insts.length < G.W.qRun
    · exact v.trans (pos (by unfold due; omega))
    · rw [price_pure (y := (none, s)) ?_]; exact Nat.zero_le _
      rw [serve]; split
      · exact if_neg fun a => c a.2.1
      · rfl
  | step m r =>
    by_cases c : ∃ i a, s.insts[m]? = some (i, some a)
    · obtain ⟨i, a, e⟩ := c
      exact v.trans (pos ((Nat.le_add_left ..).trans (due_set (o := none) e (by cases a <;> simp [stage]))))
    · rw [price_pure (y := (none, s)) ?_]; exact Nat.zero_le _
      rw [serve]; split
      · rename_i e; exact absurd ⟨_, _, e⟩ c
      · rfl
  | request n l y =>
    dsimp only at v; rw [if_neg fun ⟨z, u⟩ => by cases h.1 _ (List.mem_of_getElem? u)] at v; exact v.trans (Nat.zero_le _)
  | recover | away => exact v.trans (Nat.le_add_left ..)
theorem spends_leaves {Q α : Type} {R : Q → Type} {P : α → Prop} {p : Prog Q R α} (h : Leaves P p) :
    Law.Spends (fun _ => false) (alone p) 0 fun y _ => P y := by
  induction p with
  | ret a => exact h
  | draw q f ih => exact fun b _ => ih b (h b)
  | ask x f ih => exact ⟨le_rfl, fun y => ih y (h y)⟩
theorem billed_one (hR : G.W.qG ≤ 1) {p : Prog (Call T) Call.Reply (Forgery G)} {s : Up T} {b c n : ℕ} (h : Lone s)
    (hb : Law.Calls Call.isRecover p b) (hc : Law.Calls Call.isAway p c)
    (l : due s.insts * keyed G + b * ((69 * G.width + 22) * width G) + c * (7 * width G) ≤ n) :
    Billed (upper C' ld T 0) Call.isOra (price C' ld 0 cost) p s n := by
  induction p generalizing s b c n with
  | ret f => trivial
  | draw q k ih => exact fun d e => ih d h (hb d e) (hc d e) l
  | ask x k ih =>
    show if x.isOra then ∀ y, Billed (upper C' ld T 0) Call.isOra (price C' ld 0 cost) (k y) s n else
      price C' ld 0 cost x s ≤ n ∧ Law.Spends (fun _ => false) ((upper C' ld T 0).host x s) 0 fun y _ =>
        Billed (upper C' ld T 0) Call.isOra (price C' ld 0 cost) (k y.1) y.2 (n - price C' ld 0 cost x s)
    have b₁ := hb.1; have c₁ := hc.1; have b₂ := hb.2; have c₂ := hc.2
    have e : extra G x = (Call.isRecover x).toNat * ((69 * G.width + 22) * width G) + (Call.isAway x).toNat * (7 * width G) := by
      cases x <;> simp [extra, Call.isRecover, Call.isAway]
    generalize (Call.isRecover x).toNat = u at b₁ b₂ e
    generalize (Call.isAway x).toNat = v at c₁ c₂ e
    have s₁ := Nat.sub_mul b u ((69 * G.width + 22) * width G); have s₂ := Nat.sub_mul c v (7 * width G)
    have t₁ := Nat.mul_le_mul_right ((69 * G.width + 22) * width G) b₁; have t₂ := Nat.mul_le_mul_right (7 * width G) c₁
    split_ifs with o
    · exact fun y => ih y h (b₂ y) (c₂ y) (by omega)
    have w := lone_serve (C' := C') (ld := ld) (cost := cost) hR x o h
    refine ⟨?_, (spends_leaves w).imp fun y _ z => ih y.1 z.1 (b₂ y.1) (c₂ y.1) (by have := z.2; omega)⟩
    have := price_due (C' := C') (ld := ld) (cost := cost) x o h; omega
theorem one : One := fun G T C' ld cost b c A hR hb hc _ =>
  (spends_leaves (P := fun y : _ × Up T => y.2.insts = [] ∧ y.2.signers = [])
    (leaves_bind (leaves_true _) fun _ _ => by exact And.intro rfl rfl)).imp
    fun y _ e => billed_one hR ⟨by simp [e.2], by simp [e.1]⟩ (hb y.1) (hc y.1) (by simp [e.1, due, single])
theorem under' : Under := fun G b c h => by
  have := width_small (G := G)
  have u : (69 * G.width + 22) * width G ≤ keyed G := Nat.mul_le_mul (by nlinarith [Nat.zero_le G.width]) (by omega)
  have v : 7 * width G ≤ keyed G := Nat.mul_le_mul (by nlinarith [Nat.zero_le G.width]) (by omega)
  have := Nat.mul_le_mul_left b u; have := Nat.mul_le_mul_left c v; have := Nat.mul_le_mul_right (keyed G) h
  simp only [single, Nat.add_mul] at *; omega
theorem oneClaims : OneClaims := ⟨one, under'⟩
end Rime.Costs
