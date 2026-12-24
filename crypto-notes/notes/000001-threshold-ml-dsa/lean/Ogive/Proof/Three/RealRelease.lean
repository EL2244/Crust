import Ogive.Proof.Three.RealScore
/-! # Release on both sides -/
noncomputable section
namespace Ogive.Three.Proof.RealStep
open Classical Finset Common Common.Hop Three.Front
open Function hiding eval
variable {Γ : Setting} {α : Type} {g : Table Γ} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e e' : Extra Γ} {σ : State Γ} {i : Γ.Party} {d₁ : Hash}

theorem coded_own (p : Fin 3) (z : Fin 3 → Vec 5 (ZMod p')) (R : Resp) : coded p (fun c => if c = p + 1 then 0 else z c) R = coded p z R := by
  fin_cases p <;> simp [coded, Form.part]
section
variable (G : Ogive.Table .three Γ) (S : Seats Γ) (pid lb : Hash)
def hBlind' (k : Key) : Resp := G (pt (.blind k lb))
def hBlind : Resp := hBlind' G lb (G (ky (.common (univ.image S) pid)))
theorem ev_blind (k) : eval (α := no_index Resp) G (H (.blind k lb)) = hBlind' G lb k := rfl
def sealsOf (q : Fin 3) : Key := eval G (sealOf S q lb)
theorem ev_seal (q) : eval G (sealOf S q lb) = sealsOf G S lb q := rfl
/-- The responses of all groups. -/
def answers (A : Mat) (s : Γ.Party → Pair) (x : Attempt) (c : Rime.Challenge) (k : Fin 3) : Vec 5 (ZMod p') :=
  response ((eval G (nonce A x.pid S x.toss x.j k)).getD 0).1 c (triple s S k)
end
variable (g a i) in
/-- Half and keys. -/
def gift (s : Γ.Party → Pair) (Q : Pool Γ) (pid : Hash) (x : Attempt) (c : Rime.Challenge) (pb lb : Hash) : Resp × (Fin 3 → Key) :=
  (coded Q.p (answers (ora g) Q.S a.2 s x c) (hBlind (ora g) Q.S pid lb) + hMask (ora g) pb i (sealsOf (ora g) Q.S lb Q.p), eval (ora g) (covered pid Q.S Q.p lb))
theorem ev_halves (Q : Pool Γ) (pid r x c lb) : eval (plainAns g) (realHalves a.2 Q pid r x₀ x c lb) =
    fun p => coded p (answers (ora g) Q.S a.2 (allOf r x₀) x c) (hBlind (ora g) Q.S pid lb) := by
  simp only [realHalves, eval_bind, eval_run, eval_each, eval_map, blind_nonce]
  rw [ev_if]; split_ifs <;> rfl
theorem ev_release {r t L Q n told y z w} (fine : e.Fine) (hk : β.key = some (r, t)) (hat : β.at i d₁ = some (L, Q)) (me : Q.S Q.p = i)
    (hy : (β.stages (i, d₁)).getLast? = some y) (hz : (e.digs (i, d₁)).getLast? = some z) (hw : y.st.places[n - 1]? = some w) :
    let V := vaultOn a x₀ g (.release i d₁ n told) (β, e); let pb := hAsked (ora g) y.pb (.release n told)
    let lb := hCall (ora g) (claimOf (ora g) Q L.pid z.d y.st told (claimed n) n) n; let R := gift g a i (allOf r x₀) Q L.pid w.2.1 w.2.2.c pb lb
    let β₁ : Books Γ := { β with gave := update β.gave (i, d₁) (some ⟨n, told, pb, R.1, R.2⟩) }
    V.2.2.odd ∨ ∃ c e', e'.Fine ∧ e'.digs = e.digs ∧ e'.lbs = update e.lbs (i, d₁) (some (c, n, lb)) ∧ (V = (R, β₁, e') ∨
      (∀ q, q ≠ Q.p → Q.S q ≠ Γ.u → (e.lbs (Q.S q, d₁)).map (·.2.2) = some lb) ∧ V = (R, unsealed β₁ Q d₁ (sealsOf (ora g) Q.S lb), e')) := by
  simp only [vault_fine _ _ _ _ _ _ fine, step, hk, hat, release, eval_bind, eval_run, ev_asked, hy, Option.elim_some, show v₀.named = false from rfl,
    Bool.false_eq_true, if_false, releaseByDigest, hz, hw, Option.bind_some, Option.map_some, ev_claim, ev_call, blind_points, blind_told, claimOf]
  generalize eval (ora g) (toldOf Q L.pid y.st told (claimed n) n) = c
  generalize hCall (ora g) (hClaim (ora g) z.d c n (claimed n)) n = lb
  generalize hAsked (ora g) y.pb (.release n told) = pb
  rw [ev_if]
  split_ifs
  swap
  · exact .inl trivial
  refine .inr ⟨c, { e with gives := e.gives + 1, lbs := update e.lbs (i, d₁) (some (c, n, lb)) }, ⟨fine.1, fine.2⟩, rfl, rfl, ?_⟩
  simp only [eval_map, onLabel, show v₀.keys = false from rfl, show v₀.halves = false from rfl, Bool.false_eq_true, if_false, eval_bind, eval_run, blind_covered]
  rw [ev_if]
  split_ifs with last
  · simp only [eval_bind, eval_sec, eval_pure, ev_halves, eval_open', ev_mask, plainAns, ev_seal]; exact .inr ⟨last, rfl⟩
  · simp only [eval_bind, eval_sec, eval_pure, ev_halves, plainAns]; subst me; exact .inl rfl
theorem seat_same {j pid P Q} (h : β.seat i pid = some Q) (h' : β.seat j pid = some P) : P.S = Q.S ∧ ∀ x : ∃ q, Q.S q = j, P.p = x.choose := by
  unfold Books.seat at h h'
  cases p : β.pools pid with
  | none => rw [p] at h; cases h
  | some => rw [p] at h h'; cases h; cases h'; exact ⟨rfl, fun x => dif_pos x⟩
theorem unsealed_eq (β : Books Γ) (Q d s) : (unsealed β Q d s).key = β.key ∧ (unsealed β Q d s).pools = β.pools ∧ (unsealed β Q d s).lists = β.lists ∧
    (unsealed β Q d s).sent = β.sent ∧ (unsealed β Q d s).opens = β.opens ∧ (unsealed β Q d s).stages = β.stages ∧ ∀ y, (unsealed β Q d s).sealed y =
      if h : (y.2 = d ∧ y.1 ≠ Γ.u) ∧ ∃ q, Q.S q = y.1 then some (s h.2.choose) else β.sealed y := by simp only [unsealed, and_self, implies_true]
/-- The seals that a release opens are those that the parties hold. -/
theorem Rel.unseal (h : Rel g a x₀ β e σ) {L Q lb} (hat : β.at i d₁ = some (L, Q)) (all : ∀ q, Q.S q ≠ Γ.u → (e.lbs (Q.S q, d₁)).map (·.2.2) = some lb) :
    Rel g a x₀ (unsealed β Q d₁ (sealsOf (ora g) Q.S lb)) e σ := by
  obtain ⟨key, pools, lists, sent, opens, stages, sealed⟩ := unsealed_eq β Q d₁ (sealsOf (ora g) Q.S lb)
  generalize unsealed β Q d₁ (sealsOf (ora g) Q.S lb) = β' at *
  refine ⟨h.fine, key ▸ h.key, pools ▸ h.making, h.keyed, lists ▸ h.log, lists ▸ h.same, lists ▸ pools ▸ h.seated, fun y x => ?_, fun j => ?_⟩
  · rw [lists] at x; refine ⟨(h.empty y x).1, (sealed y).trans ?_⟩
    split_ifs with c
    · obtain ⟨⟨c, u⟩, q, z⟩ := c
      have := all q (z ▸ u); rw [z, ← c, (h.empty y x).1] at this; cases this
    · exact (h.empty y x).2
  have k := h.kept j
  refine ⟨fun pid P y => by simpa only [Books.seat, pools] using k.pools pid P y, sent ▸ k.committed, opens ▸ k.opened, fun d l y => ⟨lists ▸ (k.lists d l y).1, ?_⟩⟩
  obtain ⟨⟨m, lst⟩, st⟩ := k.lists d l y
  by_cases c : (d = d₁ ∧ j ≠ Γ.u) ∧ ∃ q, Q.S q = j
  swap
  · exact st.congr pools ⟨by rw [lists], by rw [stages], (sealed _).trans (dif_neg c), rfl, rfl⟩
  obtain ⟨⟨rfl, u⟩, q, rfl⟩ := id c
  have lb' := all q u
  generalize l.more.phase = ph at st ⊢
  cases ph with
  | listed => rw [st.2.1] at lb'; cases lb'
  | scored => rw [st.2.2.1] at lb'; cases lb'
  | released s called =>
  obtain ⟨c', x, real, -⟩ := st
  rw [x] at lb'; cases lb'
  refine ⟨c', x, by simpa only [Books.at, Books.seat, lists, pools] using real, .inr ((sealed _).trans ((dif_pos c).trans (congrArg some ?_)))⟩
  obtain ⟨L₀, hL, z⟩ := Option.bind_eq_some_iff.1 hat
  obtain ⟨Q₀, hQ, z⟩ := Option.bind_eq_some_iff.1 z
  cases z
  obtain ⟨P, hP, z'⟩ := h.at lst
  cases h.same _ _ _ _ _ hL lst
  obtain ⟨s₁, s₂⟩ := seat_same hQ hP
  rw [real _ _ z', s₁, s₂ c.2]; rfl
theorem fits_release (h : Rel g a x₀ β e σ) (i d₁ n told) {s} (hs : σ.key = some s) : Fits g a x₀ σ i (eval (ora g) (Three.release a.2 s i (σ.keepers i) d₁ n told))
    (onHost (vaultOn a x₀ g) (Clerk.release i (strip (σ.keepers i)) d₁ n told) (β, e)) := by
  have kept := h.kept i
  have no : Fits (α := Option (Resp × (Fin 3 → Key))) g a x₀ σ i (none, (σ.keepers i).setList d₁ none) ((none, (strip (σ.keepers i)).setList d₁ none), β, e) :=
    .inr ⟨rfl, (strip_setList _ d₁ none).symm, h.quiet (kept.setList_none _)⟩
  simp only [Three.release, Clerk.release, eval_orElse, eval_optionBind, eval_need, on_orElse, on_optionBind, on_need, on_test,
    show (strip (σ.keepers i)).lists d₁ = ((σ.keepers i).lists d₁).map stripL from rfl, show (strip (σ.keepers i)).pools = (σ.keepers i).pools from rfl]
  cases hl : (σ.keepers i).lists d₁ with
  | none => exact no
  | some l =>
  simp only [Option.map_some, Option.elim_some, Option.bind_some, show (stripL l).pid = l.pid from rfl, show (stripL l).more = turn l.more.phase from rfl]
  cases hP : (σ.keepers i).pools l.pid with
  | none => exact no
  | some P =>
  obtain ⟨r, hk, hs'⟩ := h.has_key hP
  cases hs.symm.trans hs'
  obtain ⟨me, J, seat⟩ := kept.pools _ P hP
  obtain ⟨⟨m, x⟩, st⟩ := kept.lists _ l hl
  have hat : β.at i d₁ = some (⟨l.pid, l.mu, l.places, m⟩, bare P J) := by obtain ⟨Q, y, z⟩ := h.at x; cases seat.symm.trans y; exact z
  simp only [Option.isSome_some, if_true, Option.elim_some, Option.bind_some]
  cases ph : l.more.phase with
  | listed | released => exact no
  | scored coin d₂ d done sg =>
  rw [ph] at st
  obtain ⟨⟨y, hy, e₁, -, -, -, rfl⟩, ⟨z, hz, rfl⟩, op⟩ := st
  simp only [turn, eval_optionBind, eval_test, eval_need, eval_claim, eval_up, on_optionBind, on_test, on_need, on_lift, on_ask, on_optionPure, List.getElem?_map]
  by_cases t : 1 ≤ n ∧ told = below y.st.places.length told
  swap
  · rw [if_neg (c := 1 ≤ n ∧ _) (by rwa [List.length_map])]
    by_cases t₁ : 1 ≤ n
    · simp only [if_neg fun x => t ⟨t₁, x⟩, Option.bind_none, Option.bind_fun_none]; exact no
    · simp only [if_neg t₁]; exact no
  rw [if_pos (c := 1 ≤ n ∧ _) (by rwa [List.length_map])]
  simp only [if_pos t.1, if_pos t.2, Option.bind_some, Option.elim_some]
  cases hw : y.st.places[n - 1]? with
  | none => exact no
  | some w =>
  simp only [Option.map_some, Option.elim_some, Option.bind_some, eval_bind, eval_pure, ev_call, ev_asked, ev_mask, ev_seal, ev_blind, eval_F, eval_own, eval_map, coded_own, ← e₁]
  rcases ev_release (g := g) (a := a) (x₀ := x₀) (told := told) h.fine hk hat me hy hz hw with odd | ⟨c, e', fine, digs, lbs, ev⟩
  · exact .inl odd
  generalize hlb : hCall (ora g) (claimOf (ora g) (bare P J) l.pid z.d y.st told (claimed n) n) n = lb at lbs ev
  rw [show hCall (ora g) (claimOf (ora g) P l.pid z.d y.st told (fun e => if e.val + 1 = n then 1 else 0) n) n = lb from hlb]
  generalize hAsked (ora g) y.pb (.release n told) = pb at ev ⊢
  have ag (y) (c : y ≠ (i, d₁)) (v) : Agree β { β with gave := v } e e' y := ⟨rfl, rfl, rfl, by rw [digs], by rw [lbs, upd_ne c]⟩
  have rel (v) : Rel g a x₀ { β with gave := v } e' { σ with keepers := update σ.keepers i ((σ.keepers i).setList d₁
      (some { l with more := ⟨pb, .released (sealsOf (ora g) P.S lb P.p) w.1⟩ })) } := by
    refine h.update fine rfl rfl rfl (fun y n => ⟨?_, (h.empty y n).2⟩) (fun j c => (h.kept j).agree rfl rfl rfl fun _ => ag _ (fun x => c (congrArg Prod.fst x)) _)
      (kept.setList rfl rfl rfl (fun _ c => ag _ (fun x => c (congrArg Prod.snd x)) _) ⟨⟨m, x⟩, (c, n, lb), by rw [lbs, upd_self], fun L Q y => ?_, .inl op.2⟩)
    · rw [lbs, upd_ne fun c => by rw [c, x] at n; cases n]; exact (h.empty y n).1
    · cases hat.symm.trans y; rfl
  rcases ev with ev | ⟨last, ev⟩ <;> rw [ev]
  · exact .inr ⟨rfl, by rw [strip_setList]; rfl, rel _⟩
  · refine .inr ⟨rfl, by rw [strip_setList]; rfl, (rel _).unseal (i := i) hat fun q u => ?_⟩
    by_cases c : P.S q = i
    · rw [show (bare P J).S q = i from c, lbs, upd_self]; rfl
    · rw [lbs, upd_ne fun x => c (congrArg Prod.fst x)]; exact last q (fun x => c (x ▸ me)) u
end Ogive.Three.Proof.RealStep
