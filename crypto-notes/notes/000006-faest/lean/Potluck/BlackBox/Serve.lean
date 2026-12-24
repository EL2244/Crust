import Potluck.BlackBox.Swap
import Potluck.Single.Count
/-! What the log of a run looks like. -/
namespace Faest.BlackBox
open Prog hiding pure bind
open Single (SignerQ SignerSig Book serve viaRO play)
open Single.Defer
open Single.Detach (Det)
variable {C : Ctx} {α β σ τ : Type} {N : Nat} {S S' : Sig}

def fins : Log C N → List (Fin N × C.Mu)
  | [] => []
  | .ro _ _ :: l => fins l
  | .fin j mu :: l => (j, mu) :: fins l

theorem mem_fins {l : Log C N} {j mu} (h : Event.fin j mu ∈ l) : (j, mu) ∈ fins l := by
  induction h with
  | head => exact List.mem_cons_self
  | tail e _ ih => cases e; exact ih; exact List.mem_cons_of_mem _ ih

def Once (l : Log C N) : Prop := ((fins l).map (·.1)).Nodup

def asks (t : Tag) : Log C N → Nat
  | [] => 0
  | .ro q _ :: l => asks t l + if q.tag = t then 1 else 0
  | .fin _ _ :: l => asks t l

theorem all_measure {h : Handler S S' σ} (φ : σ → Nat) {p : S.Q → Bool}
    (hh : ∀ q s, All (fun r => φ r.2 ≤ φ s + if p q then 1 else 0) (h q s)) {X : Prog S α} {n} (hX : AtMost p X n) (s) :
    All (fun r => φ r.2 ≤ φ s + n) (X.simulate h s) := by
  induction X generalizing n s with
  | pure a => exact Nat.le_add_right _ _
  | unif m k ih => exact fun i => ih i (hX i) s
  | query q k ih =>
    have ⟨h1, h2⟩ := atMost_query.1 hX
    refine (hh q s).bind fun r hr => (ih r.1 (h2 r.1) r.2).mono fun x hx => ?_
    cases e : p q <;> simp [e] at h1 hr hx <;> omega

theorem all_nested {h : Handler S S' σ} {g : Handler S' Sig.empty τ} {I : σ → τ → Prop}
    (hI : ∀ q s t, I s t → All (fun r => I r.1.2 r.2) ((h q s).simulate g t)) (X : Prog S α) {s t} (h0 : I s t) :
    All (fun r => I r.1.2 r.2) ((X.simulate h s).simulate g t) := by
  induction X generalizing s t with
  | pure a => exact h0
  | unif m k ih => exact fun i => ih i h0
  | query q k ih => rw [simulate_query, simulate_bind]; exact (hI q s t h0).bind fun r hr => ih _ hr

variable [NeZero N]

theorem pool_next {X : Prog (SignerSig C (Fin N)) α} {n} (h : X.AtMost SignerQ.isPre n) (pub) (ro : _ → _ → Prog S _) (fin) :
    All (fun r => r.2.1 ≤ n) (X.simulate (pool C pub ro fin) (0, [])) :=
  (all_measure (h := pool C pub ro fin) (·.1) (fun q s => by
    cases q
    · exact all_bind.2 (all_of_forall (fun _ => Nat.le_refl _) _)
    · exact Nat.le_refl _
    · exact all_bind.2 (all_of_forall (fun _ => Nat.le_refl _) _)) h (0, [])).mono fun _ h => by simpa using h

theorem pool_asks {X : Prog (SignerSig C (Fin N)) α} {t n} (h : X.AtMost (SignerQ.isRO t) n) (pub) (ro : _ → _ → Prog S _) (fin) :
    All (fun r => asks t r.2.2 ≤ n) (X.simulate (pool C pub ro fin) (0, [])) :=
  (all_measure (h := pool C pub ro fin) (asks t ·.2) (fun q s => by
    cases q
    · exact all_bind.2 (all_of_forall (fun _ => all_pure.2 (by simp [asks, SignerQ.isRO])) _)
    · exact Nat.le_refl _
    · exact all_bind.2 (all_of_forall (fun _ => Nat.le_refl _) _)) h (0, [])).mono fun _ h => by simpa [asks] using h

variable (pub : Fin N → C.Pub) (ro : Log C N → Hash C.P.M) (fin : Fin N → C.Mu → Vector C.K 7 × Option (Signature C.P))

def purePool : Handler (SignerSig C (Fin N)) Sig.empty (Nat × Log C N) :=
  pool C pub (fun l q => .pure (ro l q)) fun j mu => .pure (fin j mu)

variable {pub ro fin}

theorem fix_pool {H : Hash C.P.M} {ro' fin'} (h1 : ∀ l q, fix H (ro' l q) = .pure (ro l q))
    (h2 : ∀ j mu, fix H (fin' j mu) = .pure (fin j mu)) (X : Prog (SignerSig C (Fin N)) α) (s) :
    fix H (X.simulate (pool C pub ro' fin') s) = X.simulate (purePool pub ro fin) s := by
  rw [fix, lift_simulate]; congr 1; funext q s
  cases q
  · exact (fix_bind H _ _).trans (by rw [h1]; rfl)
  · rfl
  · exact (fix_bind H _ _).trans (by rw [h2]; rfl)

theorem via_pool (hro : ∀ q a l, ro (.ro q a :: l) = ro l) {P} {p : Prog C.O α} (hp : Det P p) (n l) :
    ∃ l', (viaRO C p).simulate (purePool pub ro fin) (n, l) = .pure (ev (ro l) p, n, l') ∧ l ⊆ l' ∧ fins l' = fins l ∧
      ro l' = ro l ∧ ∀ q k, p = .query q k → Event.ro q (ro l q) ∈ l' := by
  induction p generalizing l with
  | pure a => exact ⟨l, rfl, fun _ => id, rfl, rfl, fun _ _ h => nomatch h⟩
  | unif n k _ => exact False.elim hp
  | query q k ih =>
    obtain ⟨l', h1, h2, h3, h4, -⟩ := ih (ro l q) (hp.2 _) (.ro q (ro l q) :: l)
    rw [hro] at h1 h4
    exact ⟨l', h1, fun _ h => h2 (List.mem_cons_of_mem _ h), h3, h4, fun _ _ e => by cases e; exact h2 List.mem_cons_self⟩

variable (fin) in
/-- Every finished presignature belongs to a signed message. -/
def Booked (pk : PK C.P) (signed : C.Signed) (l : Log C N) : Prop :=
  ∀ x ∈ fins l, ∃ msg a, Event.ro ⟨.H20, C.z0 pk msg⟩ a ∈ l ∧ a.setWidth _ = x.2 ∧ (msg, (fin x.1 x.2).2) ∈ signed

omit [NeZero N] in
theorem Booked.mono {pk s s' l l'} (h : Booked fin pk s l) (h1 : s ⊆ s') (h2 : l ⊆ l') (h3 : fins l' = fins l) :
    Booked fin pk s' l' := fun x hx =>
  have ⟨m, a, b1, b2, b3⟩ := h x (h3 ▸ hx)
  ⟨m, a, h2 b1, b2, h1 b3⟩

omit [NeZero N] in
theorem Booked.push {pk s l} (h : Booked fin pk s l) (j msg) (a : C.Ans) :
    Booked fin pk ((msg, (fin j (a.setWidth _)).2) :: s) (.fin j (a.setWidth _) :: .ro ⟨.H20, C.z0 pk msg⟩ a :: l) := by
  intro x hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact ⟨msg, a, by simp, rfl, by simp⟩
  · have ⟨m, a, b1, b2, b3⟩ := h x hx
    exact ⟨m, a, by simp [b1], b2, by simp [b3]⟩

def Linear (ps : List (Option (Fin N))) (n : Nat) (l : List (Fin N)) : Prop :=
  n ≤ N → ∀ j : Fin N, l.count j + ps.count (some j) ≤ if j.val < n then 1 else 0

theorem ofNat_eq {n} (h : n + 1 ≤ N) (j : Fin N) : Fin.ofNat N n = j ↔ j.val = n := by
  rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt h]; exact eq_comm

omit [NeZero N] in
theorem count_set {l : List (Option (Fin N))} {i x} (h : l.getD i none = some x) (j) :
    l.count (some j) = (l.set i none).count (some j) + if x = j then 1 else 0 := by
  induction l generalizing i with
  | nil => simp at h
  | cons y l ih =>
    cases i with
    | zero => simp at h; simp [h, List.count_cons]
    | succ i => simp only [List.set_cons_succ, List.count_cons, ih (i := i) (by simpa using h)]; omega

theorem serve_inv (pk q) (b : Book C (Fin N)) (s : Nat × Log C N)
    (h : Booked fin pk b.signed s.2 ∧ Linear b.presigs s.1 ((fins s.2).map (·.1))) :
    All (fun r => Booked fin pk r.1.2.signed r.2.2 ∧ Linear r.1.2.presigs r.2.1 ((fins r.2.2).map (·.1)))
      ((serve C pk q b).simulate (purePool pub ro fin) s) := by
  obtain ⟨h1, h2⟩ := h
  cases q with
  | ro q => exact ⟨h1.mono (fun _ => id) (List.subset_cons_self _ _) rfl, h2⟩
  | pre =>
    refine ⟨h1, fun (hn : s.1 + 1 ≤ N) j => ?_⟩
    have := h2 (by omega) j
    show ((fins s.2).map (·.1)).count j + (b.presigs ++ [some (Fin.ofNat N s.1)]).count (some j) ≤ if j.val < s.1 + 1 then 1 else 0
    simp only [List.count_append, List.count_singleton, beq_iff_eq, Option.some.injEq, ofNat_eq hn]
    split at this <;> split <;> split <;> omega
  | sign msg rho =>
    rw [serve_sign]
    let a := ro s.2 ⟨.H20, C.z0 pk msg⟩
    show All _ ((signRest msg rho (a.setWidth _) b (b.memo.lookup (a.setWidth _, rho))).simulate (purePool pub ro fin)
      (s.1, .ro ⟨.H20, C.z0 pk msg⟩ a :: s.2))
    cases b.memo.lookup (a.setWidth _, rho) with
    | some σ => exact ⟨h1.mono (List.subset_cons_self _ _) (List.subset_cons_self _ _) rfl, h2⟩
    | none =>
      refine ⟨h1.push _ _ _, fun (hn : s.1 + 1 ≤ N) j => ?_⟩
      have := h2 (by omega) j
      show (Fin.ofNat N s.1 :: (fins s.2).map (·.1)).count j + b.presigs.count (some j) ≤ if j.val < s.1 + 1 then 1 else 0
      simp only [List.count_cons, beq_iff_eq, ofNat_eq hn]
      split at this <;> split <;> split <;> omega
  | fin i msg =>
    rw [serve_fin, finAll]
    cases e : b.presigs.getD i none with
    | none => exact ⟨h1, h2⟩
    | some x =>
      refine ⟨h1.push _ _ _, fun hn j => Nat.le_trans ?_ (h2 hn j)⟩
      show (x :: (fins s.2).map (·.1)).count j + (b.presigs.set i none).count (some j) ≤ _
      simp only [count_set e j, List.count_cons, beq_iff_eq]; omega

theorem play_inv (hro : ∀ q a l, ro (.ro q a :: l) = ro l) (strong A pk) :
    All (fun r => Booked fin pk r.1.signed r.2.2 ∧ (r.2.1 ≤ N → Once r.2.2) ∧
        Event.ro ⟨.H20, C.z0 pk r.1.msg⟩ (ro r.2.2 ⟨.H20, C.z0 pk r.1.msg⟩) ∈ r.2.2 ∧
        r.1.won = (ev (ro r.2.2) (C.verify' pk r.1.msg r.1.σ) && C.isFresh strong r.1.signed r.1.msg r.1.σ.toBits))
      ((play C (Fin N) strong A pk).simulate (purePool pub ro fin) (0, [])) := by
  simp only [play, bind_eq, pure_eq, simulate_bind, simulate_pure]
  refine (all_nested (S := C.PreSig) (h := serve C pk) (g := purePool pub ro fin)
    (I := fun b s => Booked fin pk b.signed s.2 ∧ Linear b.presigs s.1 ((fins s.2).map (·.1)))
    (serve_inv pk) (A pk) (s := {}) (t := (0, [])) ⟨fun _ h => (nomatch h), fun _ _ => Nat.zero_le _⟩).bind ?_
  rintro ⟨⟨x, b⟩, n, l⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  generalize Signature.read C.P x.2 = σ
  obtain ⟨l', e, e1, e2, e3, e4⟩ := via_pool (pub := pub) (fin := fin) hro (Single.Detach.det_verify pk x.1 σ) n l
  rw [e, pure_bind', all_pure]
  dsimp only
  rw [e3, Once, e2]
  refine ⟨h1.mono (fun _ => id) e1 e2, fun hn => List.nodup_iff_count.2 fun j => ?_, e4 _ _ rfl, rfl⟩
  have := h2 hn j
  split at this <;> omega

/-! ### The two signers under a fixed hash -/

def finAt (H : Hash C.P.M) (p : C.Presig) (nu mu : C.Mu) : Vector C.K 7 × Option (Signature C.P) :=
  (p.a, (ev H (C.challenge p.pub.ch2 p.a nu)).map fun x => mask C mu (bare p x))

theorem random_challenge (ch2 a mu) : Det (·.tag = .H23) (C.challenge ch2 a mu) := by
  suffices ∀ fuel ctr, Det (·.tag = .H23) (C.grind' ch2 a.toList mu fuel ctr) by unfold Ctx.challenge; exact this _ _
  intro fuel
  induction fuel with
  | zero => exact fun _ => trivial
  | succ n ih =>
    intro ctr
    rw [Ctx.grind']
    refine Det.bind (p := C.hash .H23 _ _) ⟨rfl, fun _ => trivial⟩ fun _ => ?_
    split
    · trivial
    · exact ih _

theorem challenge_merge (H₀ H : Hash C.P.M) (ch2 a mu) :
    ev (merge H₀ H) (C.challenge ch2 a mu) = ev H (C.challenge ch2 a mu) :=
  ev_congr (random_challenge ..) fun q h => by simp [merge, h, isRandom]

theorem fix_hand (H₀ H : Hash C.P.M) (P : Fin N → C.Presig) {ρ : Log C N → Query → Query} (ν)
    (h1 : ∀ l q, (ρ l q).tag = q.tag) (h2 : ∀ l q, q.tag ≠ .H23 → ρ l q = q) (X : Prog (SignerSig C (Fin N)) α) (s) :
    fix H (X.simulate (hand H₀ P ρ ν) s) = X.simulate (purePool (P · |>.pub) (fun l q => merge H₀ H (ρ l q))
      fun j mu => finAt (merge H₀ H) (P j) (ν j mu) mu) s := by
  unfold hand
  refine fix_pool (fun l q => ?_) (fun j mu => ?_) X s
  · simp only [merge, h1]
    split
    · rfl
    · next h => rw [h2 l q fun e => h (by rw [e]; rfl)]; rfl
  · rw [fix_bind, fix_det H (any_challenge ..), pure_bind', fix_pure, finAt, challenge_merge]

abbrev realPure (H : Hash C.P.M) (P : Fin N → C.Presig) := purePool (P · |>.pub) (fun _ => H) fun j mu => finAt H (P j) mu mu

end Faest.BlackBox
