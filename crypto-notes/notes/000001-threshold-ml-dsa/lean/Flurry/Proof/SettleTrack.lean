import Flurry.Proof.SettleFront
import Common.MLDSA
import Common.Basic
/-! # The state of the game Masks follows the history of responses -/
noncomputable section
open Common
namespace Flurry.Settle
open Classical Finset Function
variable {G : Setting}

theorem upd_self {X Y : Type} {i : DecidableEq X} (f : X → Y) (a : X) (v : Y) : @update _ _ i f a v a = v := update_self ..
theorem upd_ne {X Y : Type} {i : DecidableEq X} {a b : X} (h : a ≠ b) (f : X → Y) (v : Y) : @update _ _ i f b v a = f a :=
  update_of_ne h ..
abbrev Seen (G : Setting) := Masks.State G.N Spot Share
/-- The opening of kid has the name grp and the set D. -/
def Src (m : Mem G) (kid : Dig) (grp : Bytes) (D : Finset (Party G)) : Prop :=
  ∃ j e, (j, kid, e) ∈ m.opened ∧ e.grp = grp ∧ e.D = D
theorem Src.unique {m : Mem G} (I : m.Inv) {kid grp D grp' D'} (h : Src m kid grp D) (h' : Src m kid grp' D') :
    grp = grp' ∧ D = D' := by
  obtain ⟨j, e, he, rfl, rfl⟩ := h; obtain ⟨j', e', he', rfl, rfl⟩ := h'
  obtain rfl : e = e' := I.opened.2.2.1 _ he _ he' rfl
  exact ⟨rfl, rfl⟩
theorem Src.key {m : Mem G} (I : m.Inv) {κ k} (h : m.keys κ = some k) : Src m k.kid k.grp k.D := by
  obtain ⟨e, he, hg, -⟩ := (I.keys κ k h).2.2.2.2.2.2.1
  exact ⟨_, e, he, hg.1, hg.2.1⟩
theorem Src.mono {m m' : Mem G} (o : m.opened ⊆ m'.opened) {kid grp D} (h : Src m kid grp D) : Src m' kid grp D :=
  let ⟨j, e, he, r⟩ := h; ⟨j, e, o he, r⟩
def Spotted (m : Mem G) (l : Log G) (ct : Request G) (b : Spot) : Prop :=
  b.1 = ct.kid ∧ ∃ b' y, (.inl (.bind b' ct y), b.2) ∈ l
theorem Spotted.mono {m m' : Mem G} {l l' ct b} (h : Spotted m l ct b) (o : m.opened ⊆ m'.opened) (s : l ⊆ l') :
    Spotted m' l' ct b :=
  let ⟨h3, b', y, h4⟩ := h; ⟨h3, b', y, s h4⟩
/-- φ gives the point at which each answered request called the game. -/
structure Track (m : Mem G) (l : Log G) (φ : Request G → Spot) (s : Seen G) : Prop where
  spot : ∀ i ct, (i, ct) ∈ m.answered → Spotted m l ct (φ ct)
  done : ∀ b i, i ∈ s.done b ↔ ∃ ct, (i, ct) ∈ m.answered ∧ φ ct = b
  set : ∀ b S, s.set b = some S → ∃ i ct, (i, ct) ∈ m.answered ∧ φ ct = b ∧ S = ct.S
/-- The debts d by request are the game's, until all honest signers of the request have answered. -/
structure Owes (m : Mem G) (φ : Request G → Spot) (s : Seen G) (d : Request G → Share) : Prop where
  some : ∀ ct, (∃ i, (i, ct) ∈ m.answered) → (∃ i ∈ ct.S \ G.C, (i, ct) ∉ m.answered) → d ct = s.debt (φ ct)
  none : ∀ ct, (∀ i, (i, ct) ∉ m.answered) → d ct = 0
  free : ∀ b, (∀ i ct, (i, ct) ∈ m.answered → φ ct ≠ b) → s.debt b = 0
variable {m m' : Mem G} {l l' : Log G} {φ : Request G → Spot} {s : Seen G} {d : Request G → Share}
theorem Track.mono (h : Track m l φ s) (j : Still m m') (e : l ⊆ l') : Track m' l' φ s where
  spot i ct hi := (h.spot i ct (j.1 ▸ hi)).mono j.2 e
  done := j.1 ▸ h.done
  set := j.1 ▸ h.set
theorem Owes.mono (h : Owes m φ s d) (j : Still m m') : Owes m' φ s d := ⟨j.1 ▸ h.some, j.1 ▸ h.none, j.1 ▸ h.free⟩
theorem still_taken (m : Mem G) (t : ℕ) : Still m (taken m t) := ⟨rfl, List.Subset.refl _⟩
theorem Track.start (φ) : Track (.empty : Mem G) [] φ .empty where
  spot := nofun
  done _ _ := ⟨fun h => absurd h (notMem_empty _), nofun⟩
  set := nofun
theorem Owes.start (φ) : Owes (.empty : Mem G) φ .empty 0 := ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The facts at one Answer: the token's key k, its request ct and the point b. -/
structure Now (m : Mem G) (φ : Request G → Spot) (k : Key G) (ct : Request G) (b : Spot) : Prop where
  honest : k.i ∈ ct.S \ G.C
  new : (k.i, ct) ∉ m.answered
  same : ∀ j ct', (j, ct') ∈ m.answered → (φ ct' = b ↔ ct' = ct)
theorem found {t a ct k} (I : m.Inv) (ha : m.tokens t = some a) (hc : a.bound = some ct) (hk : m.keys a.key = some k) :
    ct.kid = k.kid ∧ k.i ∈ ct.S \ G.C ∧ (k.i, ct) ∉ m.answered := by
  obtain ⟨-, k', hk', h⟩ := I.tokens t a ha
  obtain rfl : k' = k := Option.some.inj (hk'.symm.trans hk)
  obtain ⟨h1, -, -, h2, -, -, h3, -⟩ := h ct hc
  exact ⟨h1, mem_sdiff.2 ⟨h2, (I.keys _ _ hk).2.1⟩, h3⟩
theorem Track.now {K : Mid G} (h : Track m K.log φ s) {t a ct k β} (I : m.Inv) (ha : m.tokens t = some a)
    (hc : a.bound = some ct) (hk : m.keys a.key = some k) (f : Fits K ct β) : Now m φ k ct (k.kid, β) := by
  obtain ⟨h1, h2, h3⟩ := found I ha hc hk
  refine ⟨h2, h3, fun j ct' hj => ?_⟩
  obtain ⟨s3, b', y, s4⟩ := h.spot j ct' hj
  refine ⟨fun e => (f _ _ _ _ s4).2 (by rw [e]), ?_⟩
  rintro rfl
  exact Prod.ext (s3.trans h1) ((f _ _ _ _ s4).1 rfl)
variable {k : Key G} {ct : Request G} {b : Spot} (pay a : Share)
theorem Track.passes (h : Track m l φ s) (n : Now m φ k ct b) : Masks.Passes G.Cᶜ none ⟨b, ct.S, k.i, pay⟩ s := by
  refine ⟨by simpa using n.honest, fun _ hd => ?_, fun _ => ?_⟩
  · obtain ⟨ct', h1, h2⟩ := (h.done _ _).1 hd
    exact n.new ((n.same _ _ h1).1 h2 ▸ h1)
  · show (s.set b).getD ct.S = ct.S
    cases e : s.set b with
    | none => rfl
    | some S => obtain ⟨i, ct', h1, h2, rfl⟩ := h.set b S e; rw [(n.same _ _ h1).1 h2]; rfl
theorem Track.last (h : Track m l φ s) (n : Now m φ k ct b) :
    ct.S ∩ G.Cᶜ ⊆ insert k.i (s.done b) ↔ Final ct.S k.i fun j => (j, ct) ∈ m.answered := by
  refine ⟨fun u j hj ne => ?_, fun u j hj => ?_⟩
  · obtain ⟨ct', h1, h2⟩ := (h.done _ _).1 ((mem_insert.1 (u (by simpa using hj))).resolve_left ne)
    exact (n.same _ _ h1).1 h2 ▸ h1
  · by_cases e : j = k.i
    · exact e ▸ mem_insert_self ..
    · have := u j (by simpa using hj) e
      exact mem_insert_of_mem ((h.done _ _).2 ⟨ct, this, (n.same _ _ this).2 rfl⟩)
theorem Now.update (n : Now m φ k ct b) {j ct'} (h : (j, ct') ∈ m.answered) : update φ ct b ct' = φ ct' := by
  by_cases e : ct' = ct
  · subst e; rw [update_self, (n.same _ _ h).2 rfl]
  · exact update_of_ne e ..
theorem Track.after (h : Track m l φ s) (n : Now m φ k ct b) (sp : Spotted m l ct b) (t κ : ℕ) (c : Fin 256 → ℤ) :
    Track (replied m t κ k ct c) l (update φ ct b) (s.after ⟨b, ct.S, k.i, pay⟩ a) where
  spot i ct' hi := by
    rcases List.mem_cons.1 hi with e | hi
    · obtain ⟨-, rfl⟩ := Prod.mk.inj e; rw [update_self]; exact sp
    · rw [n.update hi]; exact h.spot i ct' hi
  done b' i := by
    have old : (∃ ct', (i, ct') ∈ (replied m t κ k ct c).answered ∧ update φ ct b ct' = b') ↔
        (i = k.i ∧ b = b') ∨ i ∈ s.done b' := by
      rw [h.done]
      constructor
      · rintro ⟨ct', hi, e⟩
        rcases List.mem_cons.1 hi with u | hi
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj u; exact .inl ⟨rfl, by simpa using e⟩
        · exact .inr ⟨ct', hi, n.update hi ▸ e⟩
      · rintro (⟨rfl, rfl⟩ | ⟨ct', hi, e⟩)
        · exact ⟨ct, List.mem_cons_self, update_self ..⟩
        · exact ⟨ct', List.mem_cons_of_mem _ hi, (n.update hi).trans e⟩
    rw [old]
    simp only [Masks.State.after]
    by_cases e : b' = b
    · subst e; simp
    · rw [upd_ne e]; simp [Ne.symm e]
  set b' S hS := by
    simp only [Masks.State.after] at hS
    by_cases e : b' = b
    · subst e
      rw [upd_self, (h.passes 0 n).2.2 nofun] at hS
      exact ⟨k.i, ct, List.mem_cons_self, update_self .., (Option.some.inj hS).symm⟩
    · rw [upd_ne e] at hS
      obtain ⟨i, ct', h1, h2, h3⟩ := h.set b' S hS
      exact ⟨i, ct', List.mem_cons_of_mem _ h1, (n.update h1).trans h2, h3⟩
theorem Owes.now (h : Owes m φ s d) (n : Now m φ k ct b) : s.debt b = d ct := by
  by_cases e : ∃ i, (i, ct) ∈ m.answered
  · obtain ⟨i, hi⟩ := e
    rw [h.some ct ⟨i, hi⟩ ⟨_, n.honest, n.new⟩, (n.same _ _ hi).2 rfl]
  · rw [h.none ct fun i hi => e ⟨i, hi⟩, h.free b fun i ct' hi u => e ⟨i, (n.same _ _ hi).1 u ▸ hi⟩]
/-- d' is d off ct, and at ct it is the new debt unless this response is the last. -/
theorem Owes.after (h : Owes m φ s d) (n : Now m φ k ct b) (t κ : ℕ) (c : Fin 256 → ℤ) {d' : Request G → Share}
    (off : ∀ ct' ≠ ct, d' ct' = d ct') (at' : (¬ Final ct.S k.i fun j => (j, ct) ∈ m.answered) → d' ct = d ct + pay - a) :
    Owes (replied m t κ k ct c) (update φ ct b) (s.after ⟨b, ct.S, k.i, pay⟩ a) d' where
  some ct' h1 h2 := by
    simp only [Masks.State.after]
    by_cases e : ct' = ct
    · subst e
      obtain ⟨j, hj, hn⟩ := h2
      rw [upd_self, upd_self, h.now n]
      exact at' fun f => hn (by
        by_cases u : j = k.i
        · exact u ▸ List.mem_cons_self
        · exact List.mem_cons_of_mem _ (f j hj u))
    · obtain ⟨i, hi⟩ := h1; obtain ⟨j, hj, hn⟩ := h2
      have hi' : (i, ct') ∈ m.answered := (List.mem_cons.1 hi).resolve_left fun u => e (Prod.mk.inj u).2
      rw [upd_ne e, upd_ne fun u => e ((n.same _ _ hi').1 u), off _ e]
      exact h.some ct' ⟨i, hi'⟩ ⟨j, hj, fun u => hn (List.mem_cons_of_mem _ u)⟩
  none ct' h1 := by
    have e : ct' ≠ ct := fun u => h1 k.i (u ▸ List.mem_cons_self)
    rw [off _ e]; exact h.none ct' fun i hi => h1 i (List.mem_cons_of_mem _ hi)
  free b' h1 := by
    have e : b' ≠ b := fun u => h1 k.i ct List.mem_cons_self (u ▸ update_self ..)
    simp only [Masks.State.after]
    rw [upd_ne e]
    exact h.free b' fun i ct' hi u => h1 i ct' (List.mem_cons_of_mem _ hi) ((n.update hi).trans u)

/-! ## On a log with no clash, the check passes -/
variable (g : (z : Bytes ⊕ Own G) → Plain G z) (A : Mat)
/-- Each logged input of bind comes from openings that were read in the contexts of its kid. -/
def Traced (m : Mem G) (l : Log G) : Prop := ∀ b ct y β, (.inl (.bind b ct y), β) ∈ l → ∃ grp D sd, Src m ct.kid grp D ∧
  let st : Party G → Label G := .token ct.kid
  b = (G.row #D).b ∧ Read' ct st sd l ∧ y = tilde g A (G.row #D) ct st sd ∧ β = hAt g (.bind b ct y)
variable {g A}
theorem Traced.mono (h : Traced g A m l) (o : m.opened ⊆ m'.opened) (e : l ⊆ l')
    (n : ∀ b ct y β, (.inl (.bind b ct y), β) ∈ l' → (.inl (.bind b ct y), β) ∈ l) : Traced g A m' l' := fun b ct y β hb =>
  let ⟨grp, D, sd, h1, h2, h3, h4⟩ := h b ct y β (n _ _ _ _ hb); ⟨grp, D, sd, h1.mono o, h2, fun j hj => e (h3 j hj), h4⟩
theorem tilde_congr {ρ : Row} {st : Party G → Label G} {sd sd' : Party G → Seed}
    (h : ∀ j ∈ ct.S, GIn.commit (st j) (sd j) = .commit (st j) (sd' j)) : tilde g A ρ ct st sd = tilde g A ρ ct st sd' := by
  have : (fun j => if j ∈ ct.S then (hAt g (.commit (st j) (sd j))).2 else 0) =
      fun j => if j ∈ ct.S then (hAt g (.commit (st j) (sd' j))).2 else 0 := by
    funext j
    split_ifs with hj
    · rw [(GIn.commit.inj (h j hj)).2]
    · rfl
  rw [tilde, this, tilde]
theorem Traced.fits {K : Mid G} (h : Traced g A m K.log) (I : m.Inv) (ap : K.toKept.Apart) {b y β}
    (hb : (.inl (.bind b ct y), β) ∈ K.log) : Fits K ct β := by
  intro b' ct' y' β' hb'
  refine ⟨?_, ?_⟩
  · rintro rfl
    obtain ⟨grp, D, sd, s1, rfl, r1, rfl, rfl⟩ := h _ _ _ _ hb
    obtain ⟨grp', D', sd', s2, rfl, r2, rfl, rfl⟩ := h _ _ _ _ hb'
    obtain ⟨rfl, rfl⟩ := Src.unique I s1 s2
    rw [tilde_congr fun j hj => Sum.inl.inj (ap _ (r1 j hj) _ (r2 j hj) rfl)]
  · rintro rfl
    have := Sum.inl.inj (ap _ hb' _ hb rfl)
    exact (GIn.bind.inj this).2.1
end Flurry.Settle
