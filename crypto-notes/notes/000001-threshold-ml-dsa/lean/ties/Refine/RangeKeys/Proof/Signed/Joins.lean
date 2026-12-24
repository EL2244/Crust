import Refine.RangeKeys.Proof.Signed.Steps
/-! # Rounds 1 and 2 of the run -/
noncomputable section
namespace Refine.RangeKeys.Signed
open Aeneas Aeneas.Std Result Common Rust range_keys Spec Code Bridge Classical Function
open Refine.Nilas (label first)
open Witness (Reach start Calm τ0 update_all)
open Honest (Run fill facts got)
variable {P : Honest.Published} {grp : shape.Group} {s : State quad} {l : Fin 4}

theorem sid_free (sid x : Bytes) {c : String} (h : label c ≠ label "range-keys/commit" ∧ label c ≠ label "range-keys/draw" := by decide) :
    (Q P sid).g (label c) x = (O P).g (label c) x := by
  simp only [O, Q, tabled, if_neg h.1, if_neg h.2]
theorem dig_free (sid x : Bytes) (c : String) (h : label c ≠ label "range-keys/commit" ∧ label c ≠ label "range-keys/draw" := by decide) :
    dig (Q P sid) c x = dig (O P) c x := by rw [dig, dig, sid_free sid x h]
theorem hello_alike {O O' : Oracles} (h1 : ∀ x, dig O' "range-keys/ek" x = dig O "range-keys/ek" x)
    (h2 : ∀ x, O'.g (label "range-keys/once") x = O.g (label "range-keys/once") x) (h3 : O'.keygen = O.keygen) (g me x y) :
    hello O' g me x y = hello O g me x y := by simp only [hello, keyDig, Spec.short, oneTime, h1, h2, h3]
theorem hello_free (me : ℕ) (x y : Bytes) : hello (Q P []) (g P) me x y = hello (O P) (g P) me x y :=
  hello_alike (fun x => dig_free [] x _) (fun x => sid_free [] x) (by simp only [O, Q, tabled]) _ _ _ _
theorem join_alike {O O' : Oracles} (h : ∀ c ∈ ["range-keys/session", "range-keys/kem", "range-keys/ek", "range-keys/join"],
    ∀ x, dig O' c x = dig O c x) (hk : O'.kemKey = O.kemKey) {g : Group} {x : Greeted} {id sh τ lives seed lasting rnd y r}
    (e : x.join O g id sh τ lives seed lasting rnd = .ok (y, r)) {f : Bytes → Bytes}
    (sg : ∀ m : Bytes, m.length = 64 → id.sign O' "range-keys/join" m rnd = .ok (f m)) :
    x.join O' g id sh τ lives seed lasting rnd = .ok (y,
      (g.parties.filter (· ≠ x.me)).flatMap (fun i => O.kemKey y.seeds[i - 1]!) ++ f (joinDig O y.sid x.me y.keys)) := by
  unfold Greeted.join at e ⊢
  dsimp only at e ⊢
  split_ifs at e ⊢
  obtain ⟨σ, -, e⟩ := bind_ok e
  cases e
  simp only [sessionId, keyDig, joinDig, h "range-keys/session" (by simp), h "range-keys/kem" (by simp), h "range-keys/ek" (by simp),
    h "range-keys/join" (by simp), hk, sg _ (Honest.digest_length ..)]
  rfl
theorem hellos (S : Setup P) (hg : GroupIs grp (g P)) : Leads P grp (· = start quad) (fun _ => .hello) (R P).life (Greeted' P) := by
  have G := (facts (R P)).greets S.vouches.toFair
  refine (round hg (I := fun n s => At P (fun _ => .idle) (fun _ _ => True) s ∧ s.hall.pool.length = n ∧ ∀ j : Fin 4, j.val < n →
    ∃ p, s.hall.pool[j.val]? = some (j, p) ∧ p.read = .greeted ((R P).greeted (j.val + 1)) ∧ ProcGood (g P) p)
    fun l hl s ⟨⟨b, hx⟩, len, old⟩ => ?_).mono ?_ fun s h => ⟨h.1, fun j hj => h.2.2 j (by revert j; decide)⟩
  · have e := G.hello _ (mem_S hl)
    rw [if_pos (S.vouches.once _ (mem_S hl)), seed_eq, lasting_eq] at e
    obtain ⟨p, r', s', a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := enters S hg b hl (c := .hello) trivial (x := .idle) trivial rfl
      (y := .greeted ((R P).greeted (l.val + 1))) (r := (R P).life (l.val + 1))
      (by simp only [Ask.call, step, seed0, lasting0, Local.sid, hello_free]; exact congrArg (next .greeted) e)
      trivial trivial trivial (b.fine l)
    have n1 : s'.notes κ = s.notes κ := a5.trans (update_eq_self ..)
    refine ⟨r', s', a1, a8, a9, ⟨⟨a6, a7.1, a4 ▸ b.good, n1 ▸ b.fine, n1 ▸ b.calm, a4 ▸ b.named, a7.2⟩,
      fun j hj => ⟨by rw [a4]; exact (hx j hj).1, trivial⟩⟩, by rw [a4]; simp [Hall.leave, len], fun j hj => ?_⟩
    rw [a4]
    by_cases c : j = l
    · subst c; exact ⟨p, by simp [Hall.leave, ← len], a2, a3⟩
    · have : j.val ≠ l.val := fun e => c (Fin.ext e)
      obtain ⟨p', b1, b2⟩ := old j (by omega)
      exact ⟨p', by simp only [Hall.leave]; rw [List.getElem?_append_left (by omega)]; exact b1, b2⟩
  · rintro _ rfl
    exact ⟨⟨⟨trivial, id, fun _ => trivial, fun _ => List.nil_subset _, fun _ _ => nofun, nofun, rfl⟩, fun _ _ => ⟨rfl, trivial⟩⟩,
      rfl, nofun⟩

/-- Under the oracles of the game, Join gives the string to sign in place of the signature. -/
theorem join_free (S : Setup P) (hl : l ≠ 3) : ∃ m : Bytes, m.length = 81 ∧ ((R P).greeted (l.val + 1)).join (Q P []) (g P)
    ⟨quad.no, (k l).1, zeros 64⟩ (R P).sh (R P).τ (R P).lives (zeros 64) (zeros 32) (zeros 32) =
      .ok ((R P).joined (l.val + 1), ((g P).parties.filter (· ≠ l.val + 1)).flatMap ((R P).ek (l.val + 1)) ++ m) := by
  have e := ((facts (R P)).greets S.vouches.toFair).join _ (mem_S hl)
  rw [if_pos (S.vouches.join _ (mem_S hl)), id_eq, seed_eq, lasting_eq, rnd_eq] at e
  have sg : ∀ m : Bytes, m.length = 64 → Identity.sign (Q P []) ⟨quad.no, (k l).1, zeros 64⟩ "range-keys/join" m (zeros 32) =
      .ok (Nilas.formatted (label "range-keys/join") m) := fun m hm => by
    have : (label "range-keys/join").length = 15 := by decide
    simp only [Identity.sign, Q, tabled, based, Witness.zeros_len, if_true]
    rw [if_pos (by simp only [Nilas.formatted, List.length_cons, List.length_append, this, hm]; omega)]
  refine ⟨Nilas.formatted (label "range-keys/join") (joinDig (O P) (R P).sid (l.val + 1) ((R P).keys (l.val + 1))), ?_, ?_⟩
  · have : (label "range-keys/join").length = 15 := by decide
    simp only [Nilas.formatted, List.length_cons, List.length_append, this, joinDig, Honest.digest_length]
  refine join_alike (O := O P) (fun c hc x => ?_) (by simp only [O, Q, tabled]) e sg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl <;> exact dig_free [] x _
theorem joins (S : Setup P) (hg : GroupIs grp (g P)) (q : Slice U8) (hq : bytes q.val = (R P).lives) :
    Leads P grp (Greeted' P) (fun l => .join l τ0 q) (R P).joinMsg (At P (fun l => .joined ((R P).joined l)) (Keyed P)) := by
  refine (round hg (I := fun n s => Base P s ∧ ∀ j : Fin 4, j ≠ 3 → if j.val < n then
    (s.hall.proc κ j).read = .joined ((R P).joined (j.val + 1)) ∧ Keyed P (j.val + 1) (s.notes κ j) else
    (s.hall.proc κ j).read = .idle ∧ ∃ p, s.hall.pool[j.val]? = some (j, p) ∧ p.read = .greeted ((R P).greeted (j.val + 1)) ∧
      ProcGood (g P) p) fun l hl s ⟨b, h⟩ => ?_).mono (fun s h => ⟨h.1.1, fun j hj => ⟨(h.1.2 j hj).1, h.2 j hj⟩⟩)
    fun s h => ⟨h.1, fun j hj => by
      have : j.val < 3 := by revert j; decide
      simpa [this] using h.2 j hj⟩
  have own := h l hl
  rw [if_neg (lt_irrefl _)] at own
  obtain ⟨x1, p, at1, a2, a3⟩ := own
  have en : s.hall.enter Proc.read .idle .gone κ l (.join l τ0 q) = p := by simp [Hall.enter, x1, at1, Option.filter]
  obtain ⟨m, hm, hr⟩ := join_free S hl
  obtain ⟨p', r₂, s₂, c1, c2, c3, c4, c5, c6, c7, c8, -⟩ := enters S hg b hl (c := .join l τ0 q) trivial
    (en ▸ a3) (x := .greeted ((R P).greeted (l.val + 1))) (en ▸ a2) (y := .joined ((R P).joined (l.val + 1)))
    (by simp only [Ask.call, step, seed0, lasting0, rnd0, hq, Local.sid]; exact congrArg (next .joined) hr)
    ⟨fun κ h => absurd (Subsingleton.elim ..) h, fun x hx => (b.named x hx).trans S.sid.symm⟩ trivial (fun h => absurd x1 h) (b.fine l)
  simp only [Hall.leave, x1, at1, Option.mem_def, Option.some.injEq, exists_eq_left', and_self, if_true, c2, Hall.put] at c4
  have pr : s₂.hall.proc κ = update (s.hall.proc κ) l p' := by rw [c4]; simp only [update_self]
  have len := (Honest.join_parts S.vouches.toFair (Honest.rising_mem S.vouches.rising (mem_S hl))).1
  have sg : got ((R P).joinSign (l.val + 1)) = zeros 4627 := rfl
  refine ⟨r₂, s₂, c1, c8.trans ?_, ?_, ⟨c6, c7.1, fun j => ?_,
    c5 ▸ update_all (P := fun t : Notes => t.hashed ⊆ strings P) b.fine (b.fine l),
    c5 ▸ update_all (P := Calm) b.calm (b.calm l), ?_, c7.2⟩, fun j hj => ?_⟩
  · simp only [out, toSign, List.length_append, hm, Nat.add_sub_cancel, List.take_left', Run.joinMsg, sg]; rfl
  · have := usize_big
    rw [Run.joinMsg, List.length_append, len, sg, Witness.zeros_len, show (R P).g.n = 4 from rfl]; omega
  · rw [pr]; exact update_all (P := ProcGood (g P)) b.good c3 j
  · rw [c4]; simp only [update_self]; exact fun x h => (Option.some.inj h).symm.trans S.sid
  by_cases c : j = l
  · subst c
    rw [if_pos (Nat.lt_succ_self _), pr, update_self, c2, c5, update_self]; exact ⟨rfl, fun _ => rfl⟩
  · have ne : j.val ≠ l.val := fun e => c (Fin.ext e)
    have := h j hj
    rw [pr, update_of_ne c, c5, update_of_ne c, c4]
    simpa only [show j.val < l.val + 1 ↔ j.val < l.val by omega, List.getElem?_set_ne ne.symm] using this

end Refine.RangeKeys.Signed
