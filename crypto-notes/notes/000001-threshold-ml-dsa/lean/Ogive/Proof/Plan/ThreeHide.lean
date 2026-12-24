import Ogive.Proof.Plan.ThreeTidy
import Ogive.Proof.Shared.Countable
import Ogive.Proof.Terms.All
/-! # Three signers: the calls that read a secret, as calls of the box of terms -/
noncomputable section
namespace Ogive.Three.Proof.Hide
open Classical Finset Function Common Common.Hop Three.Front
variable {Γ : Setting} {α : Type}

/-- The token, sd and the cell of a Commit, the key and the cells of a stream, the toss with the coins and the noise of known groups, gates, shifts, keys of seals,
masks, common keys and common masks. junk is never made. -/
inductive Hd (Γ : Setting)
  | tok (pid : Hash) (a K : ℕ) (i : Γ.Party) | sd (pid : Hash) (a K : ℕ) (i : Γ.Party) | cmt (pid : Hash) (a K : ℕ) (i : Γ.Party)
  | key (G : Finset Γ.Party) (pid : Hash) | str (pid : Hash) (G : Finset Γ.Party) (x : Use Γ) | toss (pid : Hash)
  | coins (pid : Hash) (G : Finset Γ.Party) (j : ℕ) | noise (pid : Hash) (G : Finset Γ.Party) (j : ℕ) | gate (l m : Γ.Party) (ct : Hash)
  | shf (pid : Hash) (S : Seats Γ) (d₁ : Hash) (k : ℕ) | «seal» (l m : Γ.Party) (lb : Hash) | msk (pb : Hash) (S : Seats Γ) (p : Fin 3) (lb : Hash)
  | cmn (G : Finset Γ.Party) (pid : Hash) | bld (S : Seats Γ) (pid lb : Hash) | junk
namespace Hd
abbrev Val : Hd Γ → Type
  | tok .. | toss _ | junk => Hash | sd .. | gate .. => Salt | cmt .. => Hash × Pads Γ | key .. | «seal» .. | cmn .. => Key | str _ _ x => x.Ans
  | coins .. => Γ.D.Coins | noise .. => Option Γ.D.Noise | shf .. => Option (Vec 5 ℤ) | msk .. | bld .. => Resp
def law : (h : Hd Γ) → PMF h.Val
  | cmt .. => commitLaw Γ | str _ _ x => x.law | coins .. => Γ.D.coins | noise .. => Γ.D.noise | shf .. => Γ.D.shift | msk .. | bld .. => maskLaw
  | tok .. | toss _ | junk | sd .. | gate .. | key .. | «seal» .. | cmn .. => unif _
def own : Hd Γ → Bool | cmt .. | coins .. | noise .. | shf .. | msk .. | bld .. => true | str _ G _ => decide (Γ.u ∉ G) | _ => false
def rank : Hd Γ → ℕ | sd .. | str .. | coins .. | noise .. | msk .. | bld .. => 1 | cmt .. | shf .. => 2 | _ => 0
/-- The half of the place l for the group g, all halves of a list, and both keys of a seal. -/
abbrev half (pid : Hash) (S : Seats Γ) (d₁ : Hash) (g l : Fin 3) : Hd Γ := str pid (S.group g) (.half d₁ (S l))
def halves (pid : Hash) (S : Seats Γ) (d₁ : Hash) : List (Hd Γ) := (List.finRange 3).flatMap fun g => [half pid S d₁ g g, half pid S d₁ g (g + 1)]
def keys (S : Seats Γ) (p : Fin 3) (lb : Hash) : List (Hd Γ) := [«seal» (S p) (S (p + 1)) lb, «seal» (S p) (S (p + 2)) lb]
def needs : Hd Γ → List (Hd Γ)
  | sd pid a K i => [tok pid a K i] | cmt pid a K i => [sd pid a K i] | str pid G _ => [key G pid] | coins pid G _ | noise pid G _ => [key G pid, toss pid]
  | shf pid S d₁ _ => halves pid S d₁ | msk _ S p lb => keys S p lb | bld S pid _ => [cmn (univ.image S) pid] | _ => []
end Hd
abbrev Vals (Γ : Setting) := (h : Hd Γ) → h.Val
/-- The cells of the hash with names, of keyed functions and of the hash of FIPS 204. -/
abbrev atH (x : Point .three Γ) : Cell Γ := .ora (.inr (.inl x))
abbrev atF (x : Keyed Γ) : Cell Γ := .ora (.inr (.inr x))
abbrev atY (y : Bytes) : Cell Γ := .ora (.inl y)
variable (v : Vals Γ)
def coinAt (pid : Hash) (S : Seats Γ) (d₁ : Hash) (g : Fin 3) : Key := v (.half pid S d₁ g g) + v (.half pid S d₁ g (g + 1))
def sealAt (S : Seats Γ) (p : Fin 3) (lb : Hash) : Key := v (.seal (S p) (S (p + 1)) lb) + v (.seal (S p) (S (p + 2)) lb)
def Hd.point : Hd Γ → Vals Γ → Cell Γ
  | tok pid a K i, _ => atH (.token pid a K i) | sd pid a K i, v => atF (.tag i (v (tok pid a K i))) | cmt pid a K i, v => atH (.commit pid a K i (v (sd pid a K i)))
  | key G pid, _ => atF (.pool G pid) | str pid G x, v => atH (.stream (v (key G pid)) pid G x) | toss pid, _ => .toss pid
  | coins pid G j, v => atH (.stream (v (key G pid)) pid G (.nonce (v (toss pid)) j))
  | noise pid G j, v => atH (.stream (v (key G pid)) pid G (.noise (v (toss pid)) j))
  | gate l m ct, _ => atF (.gate l m ct) | shf pid S d₁ k, v => atH (.shift (coinAt v pid S d₁) d₁ k) | «seal» l m lb, _ => atF (.seal l m lb)
  | msk pb S p lb, v => atH (.mask pb (S p) (sealAt v S p lb)) | cmn G pid, _ => atF (.common G pid)
  | bld S pid lb, v => atH (.blind (v (cmn (univ.image S) pid)) lb) | junk, _ => .toss 0
/-- The one look: sd under the gates of both partners. -/
structure Gated (Γ : Setting) where (i : Γ.Party) (S : Seats Γ) (p : Fin 3) (pid : Hash) (a K : ℕ) (ct : Hash)
def Gated.reads (b : Gated Γ) : List (Hd Γ) := [.sd b.pid b.a b.K b.i, .gate (b.S (b.p + 1)) b.i b.ct, .gate (b.S (b.p + 2)) b.i b.ct]
def Gated.view (b : Gated Γ) (v : Vals Γ) : Salt := v (.sd b.pid b.a b.K b.i) + v (.gate (b.S (b.p + 1)) b.i b.ct) + v (.gate (b.S (b.p + 2)) b.i b.ct)
inductive Test (Γ : Setting)
  | coin (pid : Hash) (S : Seats Γ) (p : Fin 3) (d₁ : Hash) (c : Fin 3 → Key) | guess (S : Seats Γ) (p : Fin 3) (lb : Hash) (value : Key)
def Test.uses : Test Γ → List (Hd Γ) | coin pid S _ d₁ _ => Hd.halves pid S d₁ | guess S p lb _ => Hd.keys S p lb
def Test.holds : Test Γ → Vals Γ → Prop
  | coin pid S p d₁ c, v => update c (p + 1) 0 = update (coinAt v pid S d₁) (p + 1) 0 | guess S p lb value, v => value = sealAt v S p lb
/-- Digests, and the first 64 bytes of the hash of FIPS 204. -/
def mark : (z : Cell Γ) → z.Ans → Option (Hash ⊕ Bytes)
  | .ora (.inl _), o => some (.inr (Common.take 64 o)) | .ora (.inr (.inl (.commit ..))), x => some (.inl x.1)
  | .ora (.inr (.inl (.token ..))), d | .ora (.inr (.inl (.content ..))), d | .ora (.inr (.inl (.list ..))), d | .ora (.inr (.inl (.opened ..))), d
  | .ora (.inr (.inl (.asked ..))), d | .ora (.inr (.inl (.stage ..))), d | .ora (.inr (.inl (.claim ..))), d | .ora (.inr (.inl (.call ..))), d => some (.inl d)
  | _, _ => none
def Hd.stamp : (h : Hd Γ) → h.Val → Option (Hash ⊕ Bytes) | tok .., d => some (.inl d) | cmt .., x => some (.inl x.1) | _, _ => none
instance (z : Cell Γ) : Countable z.Ans := by
  have := Γ.D.countable.1; have := Γ.D.countable.2
  cases z <;> infer_instance
theorem coinAt_local {v v' : Vals Γ} {pid S d₁} (h : ∀ d ∈ Hd.halves pid S d₁, v d = v' d) : coinAt v pid S d₁ = coinAt v' pid S d₁ := funext fun g => by
  unfold coinAt; rw [h _ (List.mem_flatMap.2 ⟨g, List.mem_finRange g, by simp⟩), h _ (List.mem_flatMap.2 ⟨g, List.mem_finRange g, by simp⟩)]
theorem sealAt_local {v v' : Vals Γ} {S p lb} (h : ∀ d ∈ Hd.keys S p lb, v d = v' d) : sealAt v S p lb = sealAt v' S p lb := by
  unfold sealAt; rw [h _ (by simp [Hd.keys]), h _ (by simp [Hd.keys])]
variable (Γ) in
/-- **The box.** -/
abbrev box : Terms where
  Z := Cell Γ
  W := Cell.Ans
  ν := Cell.law false
  H := Hd Γ
  V := Hd.Val
  μ := Hd.law
  own := Hd.own
  rank := Hd.rank
  needs := Hd.needs
  point := Hd.point
  L := Gated Γ
  Y _ := Salt
  reads := Gated.reads
  view := Gated.view
  T := Test Γ
  uses := Test.uses
  holds := Test.holds
  D := Hash ⊕ Bytes
  mark := mark
  stamp := Hd.stamp
  countable := inferInstance
  rank_lt h := by
    cases h <;> simp [Hd.needs, Hd.rank, Hd.halves, Hd.keys]
    rintro _ _ (rfl | rfl) <;> simp
  same h _ := by cases h <;> rfl
  law h _ := by cases h <;> rfl
  mark_point h _ _ := by cases h <;> rfl
  point_local h a a' e := by
    cases h <;> simp only [Hd.point] <;> first | rw [coinAt_local e] | rw [sealAt_local e] | simp_all [Hd.needs]
  view_local b a a' e := by simp_all [Gated.view, Gated.reads]
  holds_local t a a' e := by cases t <;> simp only [Test.holds] <;> first | rw [coinAt_local e]; exact id | rw [sealAt_local e]; exact id

/-! ## The calls -/
abbrev X (Γ : Setting) := Prog (box Γ).Call Terms.Call.Reply
def put' (x : (box Γ).Call) : X Γ x.Reply := call x
def ask (z : Cell Γ) : X Γ z.Ans := put' (.ask z)
def fetch (h : Hd Γ) : X Γ h.Val := put' (.get h)
/-- The corrupt party knows the point of the handle. -/
def Hd.Known : Hd Γ → Prop
  | tok .. => True | key G _ | str _ G _ => Γ.u ∈ G | gate l m _ | «seal» l m _ => l = Γ.u ∨ m = Γ.u | _ => False
/-- Names handles in order. -/
def enter : List (Hd Γ) → X Γ Unit | [] => pure () | h :: l => do (if h.Known then put' (.bind h) else put' (.make h) : X Γ Unit); enter l
/-- Names handles and unlocks them. -/
def opens (l : List (Hd Γ)) : X Γ Unit := do enter l; put' (.unlock (· ∈ l))
/-- A call at the cost ⊤. -/
def stop : X Γ Unit := discard (fetch .junk)
def groupKeys (pid : Hash) (S : Seats Γ) : List (Hd Γ) := (List.finRange 3).map fun g => .key (S.group g) pid
def lookX : (z : Ora .three Γ) → X Γ z.Ans
  | .inr (.inl (.stream key pid G x)) => if Γ.u ∈ G then ask (atH (.stream key pid G x)) else do enter [.key G pid, .str pid G x]; fetch (.str pid G x)
  | .inr (.inr (.pool G pid)) => if Γ.u ∈ G then ask (atF (.pool G pid)) else pure 0
  | .inr (.inr (.seal l m lb)) => do enter [.seal l m lb]; fetch (.seal l m lb)
  | z => ask (.ora z)
/-- The coins and the noise of the known groups of a pool. -/
def drawnAt (pid : Hash) (S : Seats Γ) (J : ℕ) : List (Hd Γ) := (List.range J).flatMap fun j =>
  ((List.finRange 3).filter (¬ Hidden S ·)).flatMap fun g => [.coins pid (S.group g) j, .noise pid (S.group g) j]
/-- **Sec on the box.** -/
def tr : (c : Sec Γ) → X Γ c.Ans
  | .look z => lookX z
  | .pub z => ask (.ora z)
  | .toss pid S J => do enter (.toss pid :: groupKeys pid S); opens (drawnAt pid S J); fetch (.toss pid)
  | .cmt pid a K i => do enter [.tok pid a K i, .sd pid a K i, .cmt pid a K i]; fetch (.cmt pid a K i)
  | .gated i P pid a K ct => do
      enter ([.tok pid a K i, .sd pid a K i] ++ [P.p + 1, P.p + 2].flatMap fun l => [.gate (P.S l) i ct, .gate i (P.S l) ct])
      pure (← put' (.look ⟨i, P.S, P.p, pid, a, K, ct⟩), ← each 3 fun l => if l = P.p then pure 0 else fetch (.gate i (P.S l) ct))
  | .reveal pid S a K => do
      enter ((honest S).flatMap fun l => [.tok pid a K (S l), .sd pid a K (S l)]); opens ((honest S).map fun l => .cmt pid a K (S l))
  | .opening pid S d₁ L => do enter (groupKeys pid S ++ Hd.halves pid S d₁); opens ((List.range L).map (.shf pid S d₁))
  | .coin pid S p d₁ c => do enter (groupKeys pid S ++ Hd.halves pid S d₁); put' (.test (.coin pid S p d₁ c))
  | .mask pb S p lb => do enter (Hd.keys S p lb ++ [.msk pb S p lb]); fetch (.msk pb S p lb)
  | .unmask S lb l => do
      enter ((List.finRange 3).flatMap (Hd.keys S · lb)); opens (l.map fun y => .msk y.1 S y.2 lb)
      each 3 fun q => do pure ((← fetch (.seal (S q) (S (q + 1)) lb)) + (← fetch (.seal (S q) (S (q + 2)) lb)))
  | .blind S pid lb => do enter [.cmn (univ.image S) pid, .bld S pid lb]; fetch (.bld S pid lb)
  | .guess S p lb value => do enter (Hd.keys S p lb); put' (.test (.guess S p lb value))
  | .note d => put' (.note (.inl d))
  | .cell z => do stop; ask z
  | .write _ => stop

/-! ## The vault as a caller -/
abbrev Mine (Γ : Setting) := (Rho × Mat) × Option Pair × Books Γ × Extra Γ
def first : X Γ ((Rho × Mat) × Mine Γ) := do let a ← sample (unif (Rho × Mat)); let x ← sample Γ.D.piece; pure (a, a, x, .start, .start)
def serve (x : Op Γ) (s : Mine Γ) : X Γ (x.Reply × Mine Γ) := (fun y => (y.1, s.1, s.2.1, y.2)) <$> (answer late s.1 s.2.1 x s.2.2.1 s.2.2.2).via tr
def last (o : Forgery) (s : Mine Γ) : X Γ Bool := (verdict late s.1 s.2.1 o s.2.2.1 s.2.2.2).via tr
/-- The game on the box. -/
def onBox (world : Bool) (fin : Bool → (box Γ).State → Prop) : Game (Rho × Mat) (Op.Reply (Γ := Γ)) Forgery := Terms.played first serve last world fin

/-! ## The steps -/
/-- The late world of the box is the late vault, until a stop (modules Three/HideLate). -/
def Leaves' : Prop := ∀ (Γ : Setting) (B : Caller Γ), (onBox true fun b s => b ∧ ¬ s.Stop).chance B ≤ (vaultGame Γ late).chance B
/-- The plain vault wins only with a win on the box or a hit, within the charge Φ. -/
def Enters : Prop := ∀ (Γ : Setting) (B : Caller Γ) q n, Counts3 B q n → hashes q n ≤ 2 ^ 254 →
  (vaultGame Γ (plain 2)).chance B ≤ (onBox false fun b s => (b ∨ s.hit) ∧ s.charge ≤ .ofReal (frontTerm (hashes q n))).chance B
theorem hides_of (a : Enters) (b : Leaves') : Hides := fun Γ B q n c => by
  have p : 0 ≤ frontTerm (hashes q n) := by unfold frontTerm; positivity
  by_cases m : hashes q n ≤ 2 ^ 254
  · refine (a Γ B q n c m).trans ?_
    unfold onBox
    rw [← Terms.game_play]
    refine (entersTerms _ _ _ p).trans (add_le_add_left ?_ _)
    rw [Terms.game_play]; exact b Γ B
  · refine (chance_le_one _ _).trans (le_add_of_nonneg_of_le (chance_nonneg _ _) ?_)
    have : (2 : ℝ) ^ 254 ≤ hashes q n := by exact_mod_cast (not_le.1 m).le
    unfold frontTerm
    refine le_add_of_nonneg_of_le (by positivity) ?_
    rw [le_div_iff₀ (by positivity), show (2 : ℝ) ^ 256 = 4 * 2 ^ 254 by rw [show 256 = 2 + 254 from rfl, pow_add]; norm_num]
    have : (0 : ℝ) < 2 ^ 254 := by positivity
    generalize (2 : ℝ) ^ 254 = y at *
    linarith
end Ogive.Three.Proof.Hide
