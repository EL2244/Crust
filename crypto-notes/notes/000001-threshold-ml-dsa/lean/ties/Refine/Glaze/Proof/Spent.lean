import Refine.Glaze.Proof.Behind
/-! # Blocks that were used up, and labels of masks -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Rust glaze Classical History
open Common (Bytes)
variable {O : Outside} {Γ : Setting} {κ : Key} {ρ : Ranges}

/-- Block b is used, or the signer has no pool. -/
def Dead (σ : Signer) (b : ℕ) : Prop := ∀ p ∈ σ.pool, p.state[b]! = .used ∧ b < p.blocks

theorem Dead.put {σ : Signer} {p : Pool} {b b' x} (d : Dead σ b) (hp : σ.pool = some p) (n : p.state[b']! ≠ .used) :
    b' ≠ b ∧ (p.put b' x).state[b]! = .used ∧ b < p.blocks := by
  have := d p hp
  have ne : b' ≠ b := fun e => n (e ▸ this.1)
  exact ⟨ne, (put_other p ne).trans this.1, this.2⟩
theorem Dead.used {σ : Signer} {p : Pool} {b b'} (d : Dead σ b) (g : Good O Γ κ ρ σ) (hp : σ.pool = some p) :
    (p.put b' .used).state[b]! = .used ∧ b < p.blocks := by
  have := d p hp
  by_cases e : b' = b
  · exact ⟨e ▸ put_same p ((g p hp).each.2.2 ▸ e ▸ this.2), this.2⟩
  · exact ⟨(put_other p e).trans this.1, this.2⟩

theorem Dead.turn {σ σ' c r b} (d : Dead σ b) (g : Good O Γ κ ρ σ) (t : Turn O Γ κ σ c r σ') (n : ¬ Started (c, r)) :
    Dead σ' b ∧ ∀ i, 8 ≤ i → served (c, r) ≠ some (i, b) := by
  have quiet {e} : served (c, .error e) = none := by cases c <;> rfl
  have one {p' : Pool} {i b'} (h : b' ≠ b ∧ p'.state[b]! = .used ∧ b < p'.blocks) (hs : served (c, r) = some (i, b')) :
      (∀ q ∈ some p', q.state[b]! = .used ∧ b < q.blocks) ∧ ∀ i, 8 ≤ i → served (c, r) ≠ some (i, b) :=
    ⟨by rintro _ ⟨⟩; exact h.2, fun _ _ e => h.1 (by rw [hs] at e; cases e; rfl)⟩
  cases t with
  | same => exact ⟨d, by simp [quiet]⟩
  | coins => exact ⟨d, by simp [served]⟩
  | spent => exact ⟨d, by simp [quiet]⟩
  | ended => exact ⟨nofun, by simp [quiet]⟩
  | start => exact (n trivial).elim
  | early hp h1 _ _ h4 _ h6 _ h8 =>
    refine ⟨by rintro _ ⟨⟩; rw [h6, h8]; exact d _ hp, fun i hi e => ?_⟩
    rw [h1] at e; cases e; omega
  | retire hp => exact ⟨by rintro _ ⟨⟩; exact d.used g hp, by simp [served]⟩
  | unproved hp => exact ⟨by rintro _ ⟨⟩; exact d.used g hp, by simp [quiet]⟩
  | commit hp e =>
    obtain ⟨-, hs, _, _, _, _, _, -, -, -, rfl⟩ := commit_inv e
    exact one (d.put hp (by rw [hs]; nofun)) rfl
  | reveal hp e =>
    obtain ⟨-, _, _, _, _, _, _, hs, rfl⟩ := reveal_inv e
    exact one (d.put hp (by rw [hs]; nofun)) rfl
  | score hp e =>
    obtain ⟨-, _, _, _, _, _, _, hs, -, -, -, -, rfl⟩ := score_inv e
    exact one (d.put hp (by rw [hs]; nofun)) rfl
  | prove hp hc =>
    obtain ⟨rfl, -, -, hs, -⟩ := called_inv hc
    have := d.put (x := .used) hp (by rw [hs]; nofun)
    exact one ⟨this.1, (put_other (Pool.wipe Γ _ _) this.1).trans (d _ hp).1, this.2.2⟩ rfl
  | answer hp _ hs =>
    have := d.put (x := .used) hp (by rw [hs]; nofun)
    cases r with
    | error => exact ⟨by rintro _ ⟨⟩; exact this.2, by simp [quiet]⟩
    | ok => exact one this rfl

theorem none_turn {σ σ' : Signer} {c r} (d : σ.pool = none) (t : Turn O Γ κ σ c r σ') (n : ¬ Started (c, r)) :
    σ'.pool = none ∧ served (c, r) = none := by
  cases t with
  | same => exact ⟨d, by cases c <;> rfl⟩
  | coins => exact ⟨d, rfl⟩
  | spent => exact ⟨d, rfl⟩
  | ended => exact ⟨rfl, rfl⟩
  | start => exact (n trivial).elim
  | _ => simp_all

/-- A property of states that each turn keeps holds along a run, with what each turn gives. -/
theorem Goes.keeps [Ext] {g K} (S : Premises g K O ρ) {I : Signer → Prop} {ok P : Event → Prop}
    (hI : ∀ σ σ' c r, I σ → Good O (setting g) (keyOf K) ρ σ → Turn O (setting g) (keyOf K) σ c r σ' → ok (c, r) → I σ' ∧ P (c, r))
    {s h s'} (m : Goes s h s') (hs : Reached g K s) (i : I (signerOf s)) (n : ∀ x ∈ h, ok x) :
    Reached g K s' ∧ I (signerOf s') ∧ ∀ x ∈ h, P x := by
  induction m with
  | done => exact ⟨hs, i, by simp⟩
  | step a e _ ih =>
    obtain ⟨i1, p1⟩ := hI _ _ _ _ i (hs.stands S).good (History.turn (hs.took S a e)) (n _ (by simp))
    obtain ⟨b1, b2, b3⟩ := ih (.step hs a e) i1 fun x hx => n x (by simp [hx])
    exact ⟨b1, b2, by simpa [p1] using b3⟩

theorem uses_dead {σ σ' : Signer} {c r b} (g : Good O Γ κ ρ σ) (e : σ.step O Γ κ c = some (r, σ')) (u : Uses Γ σ b (c, r)) :
    Dead σ' b := by
  have gone {p : Pool} (hp : σ.pool = some p) (hb : b < p.blocks) : (p.put b .used).state[b]! = .used ∧ b < p.blocks :=
    ⟨put_same p ((g p hp).each.2.2 ▸ hb), hb⟩
  cases c with
  | prove m s =>
    cases r with
    | ok => exact u.elim
    | error a =>
      obtain ⟨p, hp, x, hx⟩ := u
      rcases onPool_cases e with ⟨-, h, -⟩ | ⟨p', p'', h1, h2, rfl⟩
      · rw [hp] at h; cases h
      obtain rfl := Option.mem_unique hp h1
      simp only [Pool.prove, hx] at h2
      rcases keep_cases h2 with ⟨-, rfl⟩ | ⟨_, h, -⟩
      · rintro _ ⟨⟩; exact gone h1 (called_inv hx).2.1
      · cases h
  | answer m =>
    have u : ∃ p ∈ σ.pool, 34 ≤ m.length ∧ m.take 32 = p.id ∧ blockIn m = b ∧ b < p.blocks ∧
      ∃ y l bd k sent, p.state[b]! = .proved y l bd k sent := by cases r <;> exact u
    obtain ⟨p, hp, u1, u2, rfl, u4, y, l, bd, k, sent, u5⟩ := u
    rcases onPool_cases e with ⟨-, h, -⟩ | ⟨p', p'', h1, h2, rfl⟩
    · rw [hp] at h; cases h
    obtain rfl := Option.mem_unique hp h1
    unfold blockIn at u4 u5
    simp only [Pool.answer, if_neg (Nat.not_lt.2 u1), if_pos (And.intro u2 u4), u5, Option.map_eq_some_iff] at h2
    obtain ⟨_, -, h2⟩ := h2
    cases h2
    rintro _ ⟨⟩; exact gone h1 u4
  | retire b' =>
    cases r with
    | error => exact u.elim
    | ok =>
      obtain rfl : b' = b := u
      have t := History.turn e
      cases t with
      | retire hp hb => rintro _ ⟨⟩; exact gone hp hb
      | early _ _ _ _ _ _ _ _ _ z => cases z
  | _ => cases r <;> exact u.elim

theorem opened_named {p : Pool} {m} : p.opened O m ≠ .error .nobody := by
  have bind {α β : Type} {x : Except Abort α} {f : α → Except Abort β} (h1 : x ≠ .error .nobody) (h2 : ∀ a, f a ≠ .error .nobody) :
      (x >>= f) ≠ .error .nobody := by
    cases x with
    | error e => exact fun h => h1 (by cases h; rfl)
    | ok a => exact h2 a
  have all {α : Type} (q : Parse α) (b : Bytes) : q.all b ≠ .error .nobody := by unfold Parse.all; split <;> nofun
  have map {α : Type} (q : Parse α) : ∀ l : List Bytes, l.mapM q.all ≠ .error .nobody := by
    intro l
    induction l with
    | nil => rw [List.mapM_nil]; nofun
    | cons a l ih => rw [List.mapM_cons]; exact bind (all _ _) fun _ => bind ih fun _ => nofun
  unfold Pool.opened
  split
  · refine bind (all _ _) fun _ => bind (map _ _) fun _ => bind ?_ fun _ => nofun
    unfold Pool.opens
    split
    · nofun
    · split <;> nofun
  · nofun

theorem spent : Spent := by
  intro _ g K O ρ S s e h s' hs m n
  cases m with
  | step a run rest =>
    have took := hs.took S a run
    refine ⟨fun b u => (rest.keeps S (I := (Dead · b)) (fun _ _ _ _ d g t n => d.turn g t n) (.step hs a run)
      (uses_dead (hs.stands S).good took u) n).2.2, fun m e => (rest.keeps S (I := (·.pool = none))
        (fun _ _ _ _ d _ t n => none_turn d t n) (.step hs a run) ?_ n).2.2⟩
    obtain ⟨e1, rfl⟩ := Prod.mk.inj e
    rw [e1] at took
    generalize signerOf _ = σ at took
    generalize signerOf _ = σ' at took ⊢
    simp only [Signer.step, Signer.ready, Option.some.injEq] at took
    split at took
    · cases took
    · split at took
      · rename_i z; cases took; exact (opened_named z).elim
      · split at took <;> cases took
        rfl

theorem Reached.after [Ext] {g K s} (h : Reached g K s) : ∃ l, After g K l s := by
  induction h with
  | new e => exact ⟨_, .new e⟩
  | step _ a e ih => obtain ⟨l, ih⟩ := ih; exact ⟨_, ih.step a e⟩
/-- The content of a proved block hashes the pool id and the block. -/
theorem content_of [Ext] {g K} (S : Premises g K O ρ) {s m} (hs : Reached g K s) {A : Asked} (hA : A.At (signerOf s) m)
    (hb : A.b < A.p.blocks) : A.bd.content = digest O.H "glaze/content" A.hashed := by
  obtain ⟨l, a⟩ := hs.after
  obtain ⟨o, -, -, -, -, k⟩ := (a.moves S).past S.shaped _ hA.1
  have := (k _ hb).1
  rw [hA.2.2.2.1] at this
  obtain ⟨t, ht, _, _, _, _, _, _, _, _, _, _, _, -, -, -, ⟨-, -, -, e⟩, -⟩ := this
  obtain rfl := Option.mem_unique ht hA.2.1
  exact e
theorem At.lt {σ : Signer} {m} {A : Asked} (g : Good O Γ κ ρ σ) (hA : A.At σ m) : A.b < A.p.blocks := by
  by_contra c
  have := hA.2.2.2.1
  rw [getElem!_neg _ _ (by rw [(g _ hA.1).each.2.2]; exact c)] at this
  cases this

theorem labels : Labels := by
  intro _ g K O ρ S s m₁ out₁ h s₁ m₂ out₂ s₂ A₁ A₂ hs m hm e h1 h2 n
  generalize ev : (Call.answer m₁, Except.ok out₁) = x at m
  cases m with
  | @step _ a r s₀ _ _ ok run rest =>
  obtain ⟨e1, rfl⟩ := Prod.mk.inj ev
  have g0 := (hs.stands S).good
  have b1 := At.lt g0 h1
  have took := hs.took S ok run
  rw [← e1] at took
  have dead : Dead (signerOf s₀) A₁.b ∧ ∀ p ∈ (signerOf s₀).pool, p.id = A₁.p.id := by
    have t := History.turn took
    generalize signerOf s₀ = σ₀ at t
    cases t with
    | early _ _ _ _ _ _ _ _ _ z => cases z
    | answer hp =>
      obtain rfl := Option.some.inj (h1.1.symm.trans hp)
      rw [← h1.2.2.1]
      exact ⟨by rintro _ ⟨⟩; exact ⟨put_same _ ((g0 _ hp).each.2.2 ▸ b1), b1⟩, by rintro _ ⟨⟩; rfl⟩
  obtain ⟨r1, inv, -⟩ := rest.keeps S (I := fun σ => ∀ p ∈ σ.pool, p.id = A₁.p.id → p.state[A₁.b]! = .used ∧ A₁.b < p.blocks)
    (ok := fun x => poolIn x ≠ some A₁.p.id) (P := fun _ => True) (fun σ σ' c r i gd t n => by
      refine ⟨fun p' hp' e' => ?_, trivial⟩
      by_cases st : Started (c, r)
      · cases t with
        | start _ _ _ _ _ _ _ _ _ a => cases hp'; exact (n (by simp [poolIn, ← a, e'])).elim
        | same => cases c <;> exact st.elim
        | early _ _ z => exact (z st).elim
        | _ => exact st.elim
      · have same : ∀ p ∈ σ.pool, p.id = p'.id := by
          intro p hp
          cases t with
          | start => exact (st trivial).elim
          | ended => cases hp'
          | same => cases Option.mem_unique hp hp'; rfl
          | coins => cases Option.mem_unique hp hp'; rfl
          | spent => cases Option.mem_unique hp hp'; rfl
          | early hq _ _ _ _ _ _ _ _ z =>
            cases hp'; cases Option.mem_unique hp hq
            cases z with
            | echo e => obtain ⟨-, _, _, _, rfl⟩ := echo_inv e; rfl
            | toss e => obtain ⟨-, _, rfl⟩ := tossed_inv e; rfl
            | link e => obtain ⟨-, _, rfl⟩ := openLinks_inv e; rfl
            | check e => obtain ⟨-, _, _, _, _, rfl⟩ := check_inv e; rfl
            | settle e => obtain ⟨-, _, _, rfl⟩ := settle_inv e; rfl
            | ready => rfl
          | commit hq e => cases hp'; cases Option.mem_unique hp hq; obtain ⟨-, -, _, _, _, _, _, -, -, -, rfl⟩ := commit_inv e; rfl
          | reveal hq e => cases hp'; cases Option.mem_unique hp hq; obtain ⟨-, _, _, _, _, _, _, -, rfl⟩ := reveal_inv e; rfl
          | score hq e =>
            cases hp'; cases Option.mem_unique hp hq; obtain ⟨-, _, _, _, _, _, _, -, -, -, -, -, rfl⟩ := score_inv e; rfl
          | retire hq => cases hp'; cases Option.mem_unique hp hq; rfl
          | prove hq => cases hp'; cases Option.mem_unique hp hq; rfl
          | unproved hq => cases hp'; cases Option.mem_unique hp hq; rfl
          | answer hq => cases hp'; cases Option.mem_unique hp hq; rfl
        exact (Dead.turn (fun p hp => i p hp ((same p hp).trans e')) gd t st).1 p' hp')
    (.step hs ok run) (fun p hp _ => dead.1 p hp) n
  have b2 := At.lt (r1.stands S).good h2
  refine ⟨fun z => ?_, content_of S hs h1 b1, content_of S r1 h2 b2⟩
  simp only [Asked.hashed, List.cons_append, List.cons.injEq] at z
  have n1 := (g0 _ h1.1).blocks.2.1
  have n2 := ((r1.stands S).good _ h2.1).blocks.2.1
  have nb : A₁.b = A₂.b := by
    have := congrArg number z.2.2.1
    rwa [two, two, number_le, number_le, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have := (inv _ h2.1 z.1.symm).1
  rw [nb, h2.2.2.2.1] at this
  cases this

end Refine.Glaze
