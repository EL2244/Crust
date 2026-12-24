import Ogive.Proof.Plan.ThreeVault
/-! # Three signers: one code for the vaults of all games: Score and Release -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front
open Rime (Challenge)
variable {Γ : Setting} {α γ : Type}
variable (v : Way) (A : Mat) (β : Books Γ) (e : Extra Γ) (i : Γ.Party) (P : Pool Γ) (pid : Hash) (r : Γ.Party → Pair) (x₀ : Option Pair) (t : Vec 6 Fq) (d₁ : Hash)

def stagedC [Zero α] (l : List γ) (x : Fin 64 → γ → C Γ α) : C Γ (Fin 64 → α) := each 64 fun k => l[k.val]?.elim (pure 0) (x k)
/-- The values o and the pieces that a Claim hashes. -/
def toldOf (st : Stage Γ) (told : Counts Γ) (claimed : Word) (n : ℕ) : Three.Code Γ (Told Γ) := do
  let o := update st.o (P.p + 1) told; let b ← pieces pid P st
  let pc (g : Fin 3) : Word := below n fun m => b g m (∑ g, o g m + Γ.ρ.lo)
  pure (o, update pc (P.p + 1) (pc P.p + pc (P.p + 2) + claimed))
/-- Mask and count of the group g, as the parties form them. -/
def realO (kit : ℕ) (places : List (ℕ × Attempt × Pick)) (g : Fin 3) : Three.Code Γ (Counts Γ) := staged places fun m x => do
  pure ((← mask pid P.S P.more.named (kit + m) g) + (← count A (allOf r x₀) P.S x.2.1 x.2.2.c g))
/-- The tables of all places on the digest d of the stage number k, with T at the own place. -/
def others (k : ℕ) (d : Hash) (st : Stage Γ) (T : Tables Γ) : Three.Code Γ (Fin 3 → Tables Γ) := each 3 fun q =>
  if P.S q = Γ.u then do pure (tables st.places.length q st.o (← pieces pid { P with p := q } st) (← own q fun g => stream pid P.S g (.stage d)))
  else pure (if q = P.p then T else (β.stages (P.S q, d₁))[k]?.elim T (·.T))
section
variable (rq : Request Γ) (coin : Fin 3 → Key) (d₂ : Hash) (places : List (ℕ × Attempt × Pick)) (noted : (Fin 3 → Counts Γ) → Tables Γ → Books Γ)
/-- Values o and tables, on the parties' digests. It is none if two inputs met in a digest. -/
def scoreByDigest : C Γ (Option ((Fin 3 → Counts Γ) × Tables Γ × Books Γ × Extra Γ)) := do
  let (n, kit) := rq.sizes; let s := places.length; let k := (β.stages (i, d₁)).length
  let (told, d₀) ← (match rq, (β.stages (i, d₁)).getLast?, (e.digs (i, d₁)).getLast? with
    | .later _ _ told, some y, some z => run do
      let c ← toldOf P pid y.st told 0 y.st.places.length; pure (some c, ← H (.claim z.d c.1 y.st.places.length 0 c.2))
    | _, _, _ => pure (none, d₂) : C Γ (Option (Told Γ) × Hash))
  let d ← run (H (.stage d₀ n kit (places.map (·.2.2.ctilde))))
  if SameStage e i d₁ ⟨coin, told, n, kit, places, d⟩ then do
    let o ← run (own P.p (realO A P pid r x₀ kit places))
    let T ← if v.tables then do
        let T := cut s (← sample (unif (Tables Γ)))
        if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.digs (P.S q, d₁))[k]?.map (·.d) = some d then run do
          let o ← each 3 (realO A P pid r x₀ kit places)
          let b ← each 3 fun g => staged places fun m _ => piece pid P.S P.more.named (kit + m) g
          let all ← others β P pid d₁ k d ⟨places, kit, o⟩ T
          pure (mend s (firstBit s fun m => ∑ g, b g m (∑ g, o g m + Γ.ρ.lo)) (∑ q, share q o (all q)) T)
        else pure T
      else run do pure (tables s P.p o (← pieces pid P ⟨places, kit, o⟩) (← own P.p fun g => stream pid P.S g (.stage d)))
    pure (some (o, T, noted o T, { e with digs := update e.digs (i, d₁) (e.digs (i, d₁) ++ [⟨coin, told, n, kit, places, d⟩]) }))
  else pure none
/-- Values o and tables, where a closing is read from the requests. It is none if the parties of a closing hold unequal picks. -/
def scoreByName : C Γ (Option ((Fin 3 → Counts Γ) × Tables Γ × Books Γ × Extra Γ)) := do
  let (n, kit) := rq.sizes; let s := places.length; let k := (β.stages (i, d₁)).length
  let o ← run (counts A P pid r kit places)
  let more : Counts Γ ← if v.bare ∨ ¬ Hidden P.S P.p then pure 0 else
    stagedC places fun _ x => (fun c : ℤ => (c : Γ.ρ.Circle)) <$> countOf v A (allOf r x₀) P.S x.2.1 x.2.2.c P.p
  let o := update o P.p (o P.p + more)
  let T := cut s (← sample (unif (Tables Γ)))
  if (noted o T).Closes P.S d₁ k rq then do
    let st : Stage Γ := ⟨places, kit, (noted o T).shown P.S d₁ k o⟩
    let first ← (if v.direct then pure (firstOf ((β.live d₁).getD []) places) else firstBit s <$> stagedC places fun m x =>
      verdictOf v A (allOf r x₀) P.S x.2.1 x.2.2.c (if v.bare then sec (.cell (.num d₁ x.1)) else run (F (.number pid (kit + m)))))
    let (d, T') ← run (close (noted o T) P pid d₁ n d₂ st first T)
    pure (if ∀ q, q ≠ P.p → P.S q ≠ Γ.u → (β.stages (P.S q, d₁))[k]?.map (·.st.places) = some places then
      some (o, T', { noted o T' with closed := update β.closed d₁ (β.closed d₁ ++ [⟨d, st, first⟩]) }, e) else none)
  else pure (some (o, T, noted o T, e))
end
variable (l : Listed (Ask .three Γ))
def score (rq : Request Γ) : C Γ (Both Γ (List ℕ × Counts Γ × Counts Γ × Tables Γ)) := do
  let (n, kit) := rq.sizes; let before := β.stages (i, d₁)
  let (coin, d₂, done, pb) ← run (begin d₁ before.getLast? rq)
  let pb ← run (H (.asked pb rq)); let places ← open' (picks A t d₁ l coin done n)
  let noted (o : Fin 3 → Counts Γ) (T : Tables Γ) : Books Γ :=
    { β with stages := update β.stages (i, d₁) (before ++ [⟨rq, pb, d₂, coin, done + n, ⟨places, kit, o⟩, T⟩]) }
  (← if v.named then scoreByName v A β e i P l.pid r x₀ d₁ rq d₂ places noted else scoreByDigest v A β e i P l.pid r x₀ d₁ rq coin d₂ places noted).elim
    (oddly β e ([], 0)) fun (o, T, β, e) => do
      pure ((places.map (·.1), o P.p + (← run (veils l.pid P d₂ places kit P.p)), ← run (veils l.pid P d₂ places kit (P.p + 2)), T), β,
        { e with kits := update e.kits (i, l.pid) (kit + places.length) })

section
variable (x : Attempt) (c : Challenge) (pb lb : Hash) (noted : Resp → (Fin 3 → Key) → Books Γ)
/-- The coded halves of all places, as the parties form them. -/
def realHalves : C Γ (Fin 3 → Resp) := do
  let z ← run (each 3 fun g => (fun y => response (y.getD 0).1 c (triple (allOf r x₀) P.S g)) <$> nonce A x.pid P.S x.toss x.j g)
  let R ← if Γ.u ∈ univ.image P.S then run (do H (.blind (← F (.common (univ.image P.S) pid)) lb)) else sec (.blind P.S pid lb)
  pure fun p => coded p z R
/-- The last honest party at a release, where the others sent uniform keys and halves. -/
def lastRelease (y : Resp × (Fin 3 → Key)) : C Γ ((Resp × (Fin 3 → Key)) × Books Γ) := do
  let keys ← run (lastKeys β P d₁ lb y.2); let sealed ← run (seals (noted y.1 keys) P pid d₁ lb)
  let n ← each 3 fun g => if Hidden P.S g then nonceOf v A P.S x.pid x.toss x.j g else pure 0
  let m ← trueHalves A P pid r run x c lb ((∑ g, n g).1 + scale c (x₀.getD 0).1)
  let z := m P.p + (← run (H (.mask pb i (sealed P.p))))
  sec (.write (unmasked β P d₁ sealed m))
  pure ((z, keys), unsealed (noted z keys) P d₁ sealed)
/-- Half and keys on lb, where last says that all other honest parties have sent Release on it. -/
def onLabel (last : Prop) : C Γ ((Resp × (Fin 3 → Key)) × Books Γ) := if v.keys then do
    let y ← sample (unif (Resp × (Fin 3 → Key))); let keys := update y.2 P.p 0
    if last then lastRelease v A β i P pid r x₀ d₁ x c pb lb noted (y.1, keys) else pure ((y.1, keys), noted y.1 keys)
  else do
    let keys ← run (covered pid P.S P.p lb)
    if last then do
      let m ← realHalves A P pid r x₀ x c lb
      let sealed ← if v.halves then do
          let sealed ← run (each 3 fun q => sealOf P.S q lb); sec (.write (unmasked β P d₁ sealed m)); pure sealed
        else sec (.unmask P.S lb (((honest P.S).filter (· ≠ P.p)).filterMap fun q => (β.gave (P.S q, d₁)).map (·.pb, q)))
      let z := m P.p + (← open' (H (.mask pb i (sealed P.p))))
      pure ((z, keys), unsealed (noted z keys) P d₁ sealed)
    else do
      let z ← if v.halves then sample (unif Resp) else do pure ((← realHalves A P pid r x₀ x c lb) P.p + (← sec (.mask pb P.S P.p lb)))
      pure ((z, keys), noted z keys)
end
section
variable (n : ℕ) (told : Counts Γ) (pb : Hash) (noted : Resp → (Fin 3 → Key) → Books Γ)
/-- The claimed bits of a Release on the n-th place. -/
def claimed : Word := fun k => if k.val + 1 = n then 1 else 0
def releaseByName : C Γ (Both Γ (Resp × (Fin 3 → Key))) := do
  let y ← sample (unif (Resp × (Fin 3 → Key))); let keys := update y.2 P.p 0
  (((β.closed d₁).getLast?.bind fun c => c.st.places[n - 1]?.map (c, ·.2)).filter fun c => (noted y.1 keys).Releases P.S d₁ n c.1).elim
    (pure ((y.1, keys), noted y.1 keys, e)) fun (c, x, pk) => do
      let lb ← run (do H (.call (← H (claimAt P c (claimed n) n)) n))
      (fun y => (y.1, y.2, e)) <$> lastRelease v A β i P pid r x₀ d₁ x pk.c pb lb noted (y.1, keys)
def releaseByDigest : C Γ (Both Γ (Resp × (Fin 3 → Key))) :=
  ((β.stages (i, d₁)).getLast?.bind fun y => (e.digs (i, d₁)).getLast?.bind fun z => y.st.places[n - 1]?.map (y, z, ·.2)).elim
    (pure (0, β, { e with lost := True })) fun (y, z, x, pk) => do
      let c ← run (toldOf P pid y.st told (claimed n) n); let lb ← run (do H (.call (← H (.claim z.d c.1 n (claimed n) c.2)) n))
      if SameCall β e i d₁ pb (c, n, lb) then
        (fun y => (y.1, y.2, { e with lbs := update e.lbs (i, d₁) (some (c, n, lb)) })) <$> onLabel v A β i P pid r x₀ d₁ x pk.c pb lb noted
          (∀ q, q ≠ P.p → P.S q ≠ Γ.u → (e.lbs (P.S q, d₁)).map (·.2.2) = some lb)
      else oddly β e 0
end
def release (n : ℕ) (told : Counts Γ) : C Γ (Both Γ (Resp × (Fin 3 → Key))) := do
  let pb ← run (H (.asked ((β.stages (i, d₁)).getLast?.elim 0 (·.pb)) (.release n told)))
  let noted (z : Resp) (keys : Fin 3 → Key) : Books Γ := { β with gave := update β.gave (i, d₁) (some ⟨n, told, pb, z, keys⟩) }
  let e := { e with gives := e.gives + 1 }
  if v.named then releaseByName v A β e i P l.pid r x₀ d₁ n pb noted else releaseByDigest v A β e i P l.pid r x₀ d₁ n told pb noted
end Ogive.Three.Proof
