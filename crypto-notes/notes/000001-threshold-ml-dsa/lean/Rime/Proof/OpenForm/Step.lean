import Rime.Proof.OpenForm.Can
import Rime.Proof.OpenForm.Spec
open Rime.Open
noncomputable section
namespace Rime.OpenForm.Blame
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Open
variable {ℓ : Line} {W : World ℓ.n}
attribute [local irreducible] sumTest cells choose gaussianSample short floorRule dec steerAt each outcome le xor live
abbrev Table (ℓ : Line) (W : World ℓ.n) := (z : Ora (signer ℓ W)) → z.Ans
abbrev Seen (ℓ : Line) (W : World ℓ.n) := (x : Ask (setting ℓ W) (Open.Point ℓ W)) → x.Reply Open.Point.Ans
def seen (τ : Table ℓ W) (a : Held (setting ℓ W)) : Seen ℓ W
  | .h x => τ (.s x) | .f y => τ (.f y) | .own u => W.prf.use a.rootKey u | .pair j u => W.prf.use (a.pairKeys j) u
theorem can_answer (τ : Table ℓ W) (a : Held (setting ℓ W)) (x b) :
    Can τ (Held.answer (T := signer ℓ W) a x) b ↔ b = seen τ a x := by cases x <;> exact Iff.rfl
variable (t : Seen ℓ W) (g : Group (setting ℓ W)) (a : Share (setting ℓ W))
@[simp] theorem ev_H (x : Open.Point ℓ W) : ev t (Open.H x) = t (.h x) := id rfl
@[simp] theorem ev_own (u : Use) : ev t (Open.own (ℓ := ℓ) (W := W) u) = t (.own u) := id rfl
@[simp] theorem ev_fips (y : Bytes) : ev t (Open.fips (ℓ := ℓ) (W := W) y) = t (.f y) := id rfl
@[simp] theorem can_H (x : Open.Point ℓ W) (b) : Can t (Open.H x) b ↔ b = t (.h x) := Iff.rfl
@[simp] theorem can_own (u : Use) (b) : Can t (Open.own (ℓ := ℓ) (W := W) u) b ↔ b = t (.own u) := Iff.rfl
def seedsOf (f : Seed) : Index ℓ → Seed × Seed := fun k => t (.own (.seeds (t (.h (.offer g.gid a.i f))))) (.ofNat _ k)
def cellsOf (f : Seed) : Index ℓ → (Dig × Key × Dig) × Dig × B 8 := fun k =>
  (t (.h (.ns g.gid a.i k (seedsOf t g a f k).1)), t (.h (.cs g.gid a.i k (seedsOf t g a f k).2)))
def uOf (f : Seed) : Dig := t (.h (.handle (digests (cellsOf t g a f))))
def vals (k : Token ℓ W) : Values ℓ :=
  let tau : Dig := t (.h (.tau g.gid a.i k.u k.salt k.S)); let sd : Seed := t (.own (.sd tau)); let c := cellsOf t g a k.f
  ⟨tau, seedsOf t g a k.f, c, fun j => nonceOf (W := W) (placeOf ℓ a.i k.S.1)
    (xor (c j).1.2.1 (t (.h (.nonce tau j))).1, xor (c j).1.2.2 (t (.h (.nonce tau j))).2),
    gaussianSample (2 ^ 32 - 16, 1) (2 ^ 28, 1) (t (.own (.dither tau))), sd, (t (.h (.cm g.gid a.i k.S sd))).1, (t (.h (.cm g.gid a.i k.S sd))).2⟩
theorem still_seeds (f) : NoDraw (seeds g a f) := fun _ _ => trivial
theorem still_opened (s) : NoDraw (opened g a s) := still_each fun _ _ _ => trivial
theorem ev_seeds (f) : ev t (seeds g a f) = seedsOf t g a f := rfl
theorem ev_opened (f) : ev t (opened g a (seedsOf t g a f)) = cellsOf t g a f := by
  simp only [opened, ev_each, ev_bind, ev_pure]; rfl
theorem can_values (k v) : Can t (values g a k) v ↔ v = vals t g a k := by
  have h : NoDraw (values g a k) := still_bind (still_seeds g a _) fun _ => still_bind (still_opened g a _) fun _ =>
    still_bind (still_call _) fun _ => still_bind (still_each fun _ => still_call _) fun _ => still_bind (still_call _) fun _ =>
    still_bind (still_call _) fun _ => still_bind (still_call _) fun _ => trivial
  rw [can_ev h]
  simp only [values, ev_bind, ev_seeds, ev_opened, ev_each, ev_pure]; rfl
theorem can_offer {o} (h : Can t (offer g a) o) : o.2 = uOf t g a o.1 := by
  obtain ⟨f, -, h⟩ := (can_bind _ _ _).1 h
  obtain ⟨x, h1, h⟩ := (can_bind _ _ _).1 h
  rw [can_ev (still_seeds g a _), ev_seeds] at h1; subst h1
  obtain ⟨y, h1, h⟩ := (can_bind _ _ _).1 h
  rw [can_ev (still_opened g a _), ev_opened] at h1; subst h1
  obtain ⟨u, h1, h⟩ := (can_bind _ _ _).1 h
  cases h1; cases h; rfl
def cont (S : SignerSet (setting ℓ W)) (c : Asked ℓ) : Content ℓ :=
  let mu := muAt (fun y => t (.f y)) g.pk (format c.ctx c.M)
  ⟨mu, c.pick, t (.h (.ct g.gid mu S c.pick (c.cms ·) c.sealed)), c.cms, c.sealed⟩
def padsOf (S : SignerSet (setting ℓ W)) (c : Content ℓ) (sd : Fin ℓ.n → Seed) (j : Fin ℓ.n) : Dig × (Index ℓ → Wrap ℓ.t) :=
  if j ∈ S.1 then t (.h (.cm g.gid j S (sd j))) else (c.cms j, 0)
def picksOf (S : SignerSet (setting ℓ W)) (c : Content ℓ) (sd : Fin ℓ.n → Seed) (m : Fin ℓ.K) : Option Pick :=
  steerAt (fun y => t (.f y)) g.A g.key ℓ.hidden c.mu (dec ℓ.t (c.sealed m - (∑ j, (padsOf t g S c sd j).2) (live ℓ.K c.pick m)))
def outsOf (k : Token ℓ W) (c : Content ℓ) (sd : Fin ℓ.n → Seed) (m : Fin ℓ.K) : Outcome × Vec 6 ℤ :=
  (picksOf t g k.S c sd m).elim (.idle, 0) fun x => let j := live ℓ.K c.pick m; let v := vals t g a k
    outcome g a k.S v j x.c (le (xor (v.cell j).2.2 (t (.h (.floor c.ct a.i j))))) (le (t (.own (.coins v.tau)) (.ofNat _ j)))
def answersOf (k : Token ℓ W) (c : Content ℓ) (sd : Fin ℓ.n → Seed) : List (Challenge × Vec 5 ℤ × Vec 6 ℤ) :=
  (List.finRange ℓ.K).filterMap fun m => match picksOf t g k.S c sd m, outsOf t g a k c sd m with
    | some x, (.answer z, res) => some (x.c, z, res) | _, _ => none
def keptOf (k : Token ℓ W) : Dig × (Index ℓ → Wrap ℓ.t) × Digests ℓ :=
  let v := vals t g a k; (v.cm, fun j => (v.high g.A j).wrap + v.pad j, digests v.cell)
def nsOf (k : Token ℓ W) (pick : Key) : List Seed :=
  ((List.finRange _).filter (· ∈ audited ℓ.K pick)).map fun j => ((vals t g a k).seed j).1
variable {t g a} {room : Room} {s : Open.Link ℓ W}
theorem step_offer {y} (h : Can t (step g a room .offer s) y) : y = (none, s, []) ∨
    s.offer = none ∧ ∃ f, y = (some (uOf t g a f), { s with offer := some (f, uOf t g a f) }, [.offer]) := by
  simp only [Open.step] at h
  split at h
  · rename_i hc
    obtain ⟨o, h1, h2⟩ := (can_bind ..).1 h
    exact .inr ⟨hc.1, o.1, by rw [h2, ← can_offer t g a h1]⟩
  · exact .inl h
theorem step_commit {u salt S y} (h : Can t (step g a room (.commit u salt S) s) y) : y = (none, s, []) ∨
    ∃ f, s.offer = some (f, u) ∧ a.i ∈ S.1 ∧ (y = (none, { s with offer := none }, [.commit]) ∨
      (∀ j, ((vals t g a ⟨f, u, salt, S⟩).nonce j).isSome) ∧ ∃ f', let x := keptOf t g a ⟨f, u, salt, S⟩
        y = (some (x.1, x.2.1, x.2.2, uOf t g a f'), ⟨some (f', uOf t g a f'), some (⟨f, u, salt, S⟩, none)⟩, [.offer, .commit])) := by
  simp only [Open.step] at h
  split at h
  · rename_i f u' e
    split at h
    · rename_i hc
      obtain ⟨rfl, hi, -⟩ := hc
      obtain ⟨v, h1, h2⟩ := (can_bind ..).1 h
      obtain rfl := (can_values ..).1 h1
      refine .inr ⟨f, e, hi, ?_⟩
      split at h2
      · rename_i hv
        obtain ⟨o, h3, h4⟩ := (can_bind ..).1 h2
        exact .inr ⟨hv.1, o.1, by rw [h4, ← can_offer t g a h3]; rfl⟩
      · exact .inl h2
    · exact .inl h
  · exact .inl h
theorem step_reveal {u pick cms sealed ctx M y} (h : Can t (step g a room (.reveal u pick cms sealed ctx M) s) y) :
    y = (none, s, []) ∨ ∃ k, s.other = some (k, none) ∧ k.u = u ∧ (y = (none, { s with other := none }, []) ∨
      ∃ rnd sig n, let c := cont t g k.S ⟨pick, cms, sealed, ctx, M⟩
        W.identity.sign (W.identity.gen a.ks).2 (ascii "rime/open-65/session") (signed g.gid (number a.i) c.ct) rnd = some sig ∧
        y = (some ((vals t g a k).sd, nsOf t g a k pick, sig), { s with other := some (k, some c) }, [.bind k.S c.ct n])) := by
  simp only [Open.step] at h
  split at h
  · rename_i k e
    split at h
    · rename_i hc
      obtain ⟨v, h1, h2⟩ := (can_bind ..).1 h
      obtain rfl := (can_values ..).1 h1
      refine .inr ⟨k, e, hc.1, ?_⟩
      split at h2
      · obtain ⟨mu, h3, h4⟩ := (can_bind ..).1 h2
        rw [can_ev (still_digest (fun _ => still_call _) _ _), ev_digest] at h3
        obtain ⟨ct, h5, h6⟩ := (can_bind ..).1 h4
        subst h3; obtain rfl := (can_H ..).1 h5
        split at h6
        · obtain ⟨rnd, -, h7⟩ := (can_bind ..).1 h6
          rw [can_pure] at h7
          cases hs : W.identity.sign (W.identity.gen a.ks).2 (ascii "rime/open-65/session") (signed g.gid (number a.i)
            (cont t g k.S ⟨pick, cms, sealed, ctx, M⟩).ct) rnd with
          | none => left; rw [h7]; erw [hs]; rfl
          | some sig => right; refine ⟨rnd, sig, format ctx M, hs, ?_⟩; rw [h7]; erw [hs]; rfl
        · exact .inl h6
      · exact .inl h2
    · exact .inl h
  · exact .inl h
theorem step_sign {u sd sig y} (h : Can t (step g a room (.sign u sd sig) s) y) : y = (none, s, []) ∨
    ∃ k c, s.other = some (k, some c) ∧ k.u = u ∧ y.2.1 = { s with other := none } ∧ y.2.2.any (· matches .offer) = false ∧
      (y.1 = none ∨ sumTest (placeOf ℓ a.i k.S.1) (answersOf t g a k c sd) ∧ y.1 = some fun m => (outsOf t g a k c sd m).1) := by
  simp only [Open.step] at h
  split at h
  · rename_i k c e
    split at h
    · rename_i hc
      refine .inr ⟨k, c, e, hc, ?_⟩
      obtain ⟨o, h1, h2⟩ := (can_bind ..).1 h
      rw [can_ev (still_each fun _ => by split <;> first | trivial | exact fun _ => trivial), ev_each] at h1
      have ho : o = padsOf t g k.S c sd := by rw [h1]; funext j; rw [ev_ite]; rfl
      subst ho
      split at h2
      · obtain ⟨p, h3, h4⟩ := (can_bind ..).1 h2
        rw [picks, can_ev (still_each fun _ => still_steer (fun _ => still_call _) _ _ _ _ _), ev_each] at h3
        have hp : p = picksOf t g k.S c sd := by rw [h3]; funext m; rw [ev_steer]; rfl
        subst hp
        obtain ⟨v, h5, h6⟩ := (can_bind ..).1 h4
        obtain rfl := (can_values ..).1 h5
        obtain ⟨R, h7, h8⟩ := (can_bind ..).1 h6
        obtain rfl := (can_own ..).1 h7
        obtain ⟨r, h9, h10⟩ := (can_bind ..).1 h8
        have hr : r = outsOf t g a k c sd := by
          rw [(can_ev (still_each fun m => ?_) _).1 h9, ev_each]
          · funext m; exact ev_elim _ _ _ _
          · generalize picksOf t g k.S c sd m = p
            cases p with
            | none => exact still_pure _
            | some x => exact fun _ => trivial
        subst hr
        rw [can_pure] at h10; subst h10
        refine ⟨rfl, rfl, ?_⟩
        dsimp only
        split
        · rename_i hs; exact .inr ⟨hs.2, rfl⟩
        · exact .inl rfl
      · rw [can_pure] at h2; subst h2; exact ⟨rfl, rfl, .inl rfl⟩
    · exact .inl h
  · exact .inl h
end Rime.OpenForm.Blame
