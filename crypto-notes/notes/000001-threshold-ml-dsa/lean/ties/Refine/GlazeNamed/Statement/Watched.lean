import Refine.GlazeNamed.Statement.Carried
/-! # Public values of a signer's pool

A program between the adversary and the host finds, from the requests, the replies and calls of oracles, the values that the
statement of a proof holds: the seed of the toss, the content of a block, its challenges, the attempt and the sent scores. It notes
them only after a call that gave a reply. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function
open Common (Bytes Prog Dig Pad call)
open Common.KeyOnly (Public)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn)
variable {Y : Setup}

abbrev Above₅ (Y : Setup) := Prog (Y.Point ⊕ Move Y) (Replies Y)
def look (z : Y.Point) : Above₅ Y (Streams.Hashes₈ Y.N z) := call (R := Replies Y) (.inl z)
def hashedAt (x : Bytes) : Above₅ Y Common.Out := look (.inl (.inl (.inl x)))
def look₁ (z : Ora Y.G) : Above₅ Y z.Ans := look (.inl (.inl (.inr (.inl (.inl z)))))
def look₂ (z : Ora₂ Y.G) : Above₅ Y z.Ans := look (.inl (.inl (.inr (.inl (.inr z)))))
def look₃ (z : Ora₃ Y.G) : Above₅ Y z.Ans := look (.inl (.inl (.inr (.inr z))))
/-- The first n bytes. -/
def cut (n : ℕ) (b : Bytes) (e : Fin n) : Fin 256 := b[e.val]!
/-- The numbers that the readers of requests use. -/
def Setup.sizes (Y : Setup) (B : Order Y.G) : Setting :=
  ⟨0, 0, 6, 5, width B.rules.ten, 0, B.K, 0, Row.window, 0, 0, 0, [], [], [], [], [], 24, 0, false, (0, 0), none, 48, 1⟩
section
variable (k : Public) (S : Finset (Party Y.ρ)) (B : Order Y.G) (p : Pool)
/-- The value at the place of member j. -/
def placeIn {α : Type} [Inhabited α] (x : List α) (j : Party Y.ρ) : α := x[p.set.idxOf j.val]!
/-- The public values of the pool after a call that gave a reply. -/
def watched : Request → Above₅ Y Pool
  | .echo m => let part (j : ℕ) := (List.range p.set.length).map fun l => (m.drop (64 * (3 * l + j))).take 64
    pure { p with roots := part 0, tossCommits := part 1 }
  | .toss m => do
    let seed ← look₂ (.toss (Common.take 64 (← hashedAt k.pk.encode)) B.sn (cut 32 p.id) (onSet S fun j =>
      (cut 64 (placeIn p p.roots j), cut 64 (placeIn p p.tossCommits j), cut 32 (m.drop (32 * p.set.idxOf j.val)))))
    pure { p with toss := some ⟨str seed, four (← look₂ (.link seed)), []⟩ }
  | .reveal m M => do
    let rest := m.drop (38 + M.length); let sums := rest.drop (64 * p.set.length)
    let cms (j : Party Y.ρ) : Dig := cut 64 (rest.drop (64 * p.set.idxOf j.val))
    let mu ← Common.digest hashedAt k.pk ([0, 0] ++ M)
    let ct ← look₁ (.content (cut 32 p.id) (cut 64 (p.toss.elim [] (·.seed))) (blockIn m) mu (onSet S cms)
      (B.read ((anyOf (padded B · = sums)).getD 0)))
    pure (p.put (blockIn m) (.bound [] ⟨str ct, mu, sums, [], [], []⟩))
  | .score m => match p.state[blockIn m]! with
    | .bound _ bd => do
      let c ← Common.each B.K fun a => do
        let pads ← forMembers (Γ := Y.G) S 0 fun j =>
          look₁ (.cellPad (cut 32 p.id) j (blockIn m) (cut 32 (m.drop (34 + 32 * p.set.idxOf j.val))) a)
        let w := B.read ((anyOf (padded B · = bd.sums)).getD 0) a - ∑ j ∈ S, JointTest.trim B.rules.ten (pads j)
        let y ← Common.each 64 fun n => hashedAt (bd.mu ++ Common.w1Encode (B.rules.high k w n))
        (fun c => (B.rules.pick k w c).map c) <$> JointTest.challenges (fun ct => hashedAt (.ofFn ct)) y
      pure (p.put (blockIn m) (.bound [] { bd with picks := .ofFn fun a => (c a).map fun c => ⟨(0, 0), [], [], chal c, none⟩ }))
    | _ => pure p
  | .prove m => pure (match p.called (Y.sizes B) m with
    | .ok (b, a, sent, _, bd) => p.put b (.proved [] 0 bd a sent)
    | .error _ => p)
  | _ => pure p
end
/-- The public values of each signer's pool, the file of that pool, and the installed files. -/
structure Watch (Y : Setup) where
  pool : Party Y.ρ → Seat Y → Option Pool := fun _ _ => none
  (file : Party Y.ρ → Seat Y → Bytes := fun _ _ => []) (files : Party Y.ρ → Sn → Option Bytes := fun _ _ => none)
def Watch.put (w : Watch Y) (i : Party Y.ρ) (a : Seat Y) (p : Pool) : Watch Y := { w with pool := update w.pool i (update (w.pool i) a (some p)) }
/-- The order under which the host runs a later call at the seat. -/
def Watch.order (w : Watch Y) (i : Party Y.ρ) (a : Seat Y) : Order Y.G := a.order 0 (w.file i a)
/-- The notes after the move y with its reply. -/
def noting (k : Public) : (y : Y.Point ⊕ Move Y) → Replies Y y → Watch Y → Above₅ Y (Watch Y)
  | .inr (.install i _ file _), some x, w => pure { w with files := update w.files i (update (w.files i) x (some file)) }
  | .inr (.send i a (.start m)), some _, w => pure ((opening₁ a.1 m).elim w fun (id, b) =>
      let set := across (G := Y.G) a.1 (·.val)
      { w.put i a ⟨str id, set, set.idxOf i.val, b, [], [], [], [], [], [], [], [], [], [], [], [], [], .started, none, .replicate b .fresh⟩ with
        file := update w.file i (update (w.file i) a ((a.2.bind (w.files i)).getD [])) })
  | .inr (.send i a x), some _, w => (w.pool i a).elim (pure w) fun p => w.put i a <$> watched k a.1 (w.order i a) p x
  | _, _, w => pure w

end Refine.Glaze.Play
