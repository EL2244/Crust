import Refine.MoulinHelpedSealed.Proof.Values
import Refine.MoulinHelpedSealed.Proof.Evals
/-! # The steps of a process at fixed tables -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
variable {G : Setup} {V α : Type}
open Moulin.Engine (nth)
open MoulinHelped.Sessions (pairOf Need In Out Mac)
namespace Fixed
variable (F : Fixed G V) {β γ : Type}
@[simp] theorem runs_pure (a : α) : F.runs (pure a) = a := rfl
@[simp] theorem runs_bind (p : Steps G α) (f : α → Steps G β) : F.runs (p >>= f) = F.runs (f (F.runs p)) := Hop.eval_bind ..
@[simp] theorem runs_map (f : α → β) (p : Steps G α) : F.runs (f <$> p) = f (F.runs p) := Hop.eval_map ..
@[simp] theorem runs_want (x : Want G) : @runs G V (no_index x.Ans) F (want x) = F.asks x := rfl
@[simp] theorem runs_each {n : ℕ} (f : Fin n → Steps G α) : F.runs (each n f) = fun j => F.runs (f j) := Hop.eval_each ..
@[simp] theorem runs_mapM (f : β → Steps G γ) (l : List β) : F.runs (l.mapM f) = l.map fun a => F.runs (f a) := eval_mapM ..
theorem runs_ite (c : Prop) [Decidable c] (p q : Steps G α) : F.runs (if c then p else q) = if c then F.runs p else F.runs q := by
  split <;> rfl
@[simp] theorem runs_drop (a : Proc G) (w : Word G) : F.runs (a.drop w) = some (w, { a with live := false }) := rfl
/-- The steps over the oracles on bytes have this value. -/
theorem eval_steps (p : Steps G α) : Hop.eval F.octet ((p.via (Want.real F.i F.store.2.1 F.store.2.2)).via F.N.oracle) = F.runs p := by
  rw [Hop.eval_via, Hop.eval_via]
  have e : (fun z => Hop.eval F.octet (F.N.oracle z)) = F.oracle := funext fun z => by cases z <;> rfl
  rw [e]; rfl
abbrev key (j : Party G) : Dig := F.store.2.1 j
/-- The draw, the secret of the draw, a run key, a tag on an entry and a view tag. -/
def drawn (s : Source) : Dig := F.point (.draw F.store.2.2 s)
def secret (s : Source) : Dig := F.point (.secret (F.drawn s) F.i (s.1 % 2 ^ 64))
def runKey (j : Party G) (rid : Dig) : Dig := F.point (.keyed (F.key j) (.run rid (pairOf F.i j)))
def markTo (l : Label) (v : Dig) (j : Party G) : Mark := F.point (.keyed (F.key j) (.mark l F.i j v))
def markFrom (l : Label) (v : Dig) (j : Party G) : Mark := F.point (.keyed (F.key j) (.mark l j F.i v))
theorem asks_ora (z) : F.asks (.ora z) = F.X.ora z := rfl
theorem asks_hash (x) : F.asks (.hash x) = F.point (.hash x.raw) := rfl
theorem asks_pub (x) : F.asks (.pub x) = F.point x := rfl
theorem asks_nonce (s) : F.asks (.nonce s) = F.point (.nonce (F.drawn s) F.i (s.1 % 2 ^ 64)) := rfl
theorem asks_seeds (s th) : F.asks (.seeds s th) = F.point (.seeds (F.secret s) th F.i) := rfl
theorem asks_runKey (j rid) : F.asks (.runKey j rid) = F.runKey j rid := rfl
theorem asks_tag (j th e) : F.asks (.tag j th e) = F.point (.keyed (F.key j) (.echo F.i j th e)) := rfl
theorem asks_check (j th e y) : F.asks (.check j th e y) = decide (y = F.point (.keyed (F.key j) (.echo j F.i th e))) := rfl
theorem asks_expects (v j y) : F.asks (.expects v j y) = decide (y = F.markFrom .view v j) := rfl
theorem asks_due (v s y) : F.asks (.due v s y) = decide (y = total ((others s F.i).map (F.markFrom .view v))) := by
  unfold asks Want.real; rw [Hop.eval_map, eval_mapM]; rfl
theorem asks_close (l v s last m) : F.asks (.close l v s last m) = ((others s F.i).map (F.markTo l v),
    if last then (others s F.i).map fun j => F.point (.markHash v j F.i (F.markFrom l v j)) else [],
    under (F.point (.cover l (total ((others s F.i).map (F.markFrom l v))) v F.i)) (List.replicate 48 0 ++ m)) := by
  have zp {α β γ : Type} (l : List α) (f : α → β) (g : α × β → γ) : (l.zip (l.map f)).map g = l.map fun a => g (a, f a) := by induction l <;> simp_all
  have pt (x : Point G) : Hop.eval F.oracle (at' x) = F.point x := rfl
  have e : Hop.eval F.oracle ((others s F.i).mapM fun j => at' (.keyed (F.store.2.1 j) (.mark l j F.i v))) = (others s F.i).map (F.markFrom l v) := eval_mapM ..
  unfold asks Want.real
  cases last <;> simp only [Hop.eval_bind, Hop.eval_pure, pt, Bool.false_eq_true, if_true, if_false] <;> rw [e] <;> simp only [eval_mapM, zp] <;> rfl
/-- The pad of the machine over s on the context v. -/
def padOn (v : Dig) (s : Finset (Party G)) : Vals := ((others s F.i).map fun j =>
  let y := F.point (.keyed (F.key j) (.pad v (pairOf F.i j))); (if F.i < j then nth y else -nth y : Vals)).sum
theorem eval_padOf (v s) : Hop.eval F.oracle (padOf F.i s fun j => at' (.keyed (F.store.2.1 j) (.pad v (pairOf F.i j)))) = F.padOn v s := by
  unfold padOf; rw [Hop.eval_map, eval_mapM]; rfl
theorem asks_deposit (rid v s) : F.asks (.deposit rid v s) = F.padOn v s := F.eval_padOf v s
theorem asks_padded (v s n own m) : F.asks (.padded v s n own m) = leaves s n own F.i (m + F.padOn v s) := by
  unfold asks Want.real; rw [Hop.eval_map, eval_padOf]
theorem asks_verdict (v s n m y) : F.asks (.verdict v s n m y) = decide (∀ k, Owns s n F.i k → (y k).2 + ((m + F.padOn v s) k).2 = 0) := by
  unfold asks Want.real; rw [Hop.eval_map, eval_padOf]
@[simp] theorem runs_deposit (rid v s) : F.runs (want (.deposit rid v s)) = F.padOn v s := F.asks_deposit ..
@[simp] theorem runs_deposit' (rid v s) : F.runs (α := Vals) (want (.deposit rid v s)) = F.padOn v s := F.asks_deposit ..
@[simp] theorem runs_padded (v s n own m) : F.runs (want (.padded v s n own m)) = leaves s n own F.i (m + F.padOn v s) := F.asks_padded ..
@[simp] theorem runs_padded' (v s n own m) : F.runs (α := Vals) (want (.padded v s n own m)) = leaves s n own F.i (m + F.padOn v s) := F.asks_padded ..
@[simp] theorem runs_verdict (v s n m y) : F.runs (want (.verdict v s n m y)) = F.asks (.verdict v s n m y) := rfl
@[simp] theorem runs_verdict' (v s n m y) : F.runs (α := Bool) (want (.verdict v s n m y)) = F.asks (.verdict v s n m y) := rfl
/-- The steps up to the next message read H, ExpandA and the tie weights alone. -/
theorem runs_asked (p : Moulin.Proof.Box.X α) : F.runs (p.via (want <| .ora ·)) = Hop.eval F.X.ora p := by
  unfold runs; rw [Hop.eval_via]; rfl
@[simp] theorem runs_hash (x) : F.runs (want (.hash x)) = F.point (.hash x.raw) := rfl
@[simp] theorem runs_hash' (x) : F.runs (α := Dig) (want (.hash x)) = F.point (.hash x.raw) := rfl
@[simp] theorem runs_nonce (s) : F.runs (want (.nonce s)) = F.asks (.nonce s) := rfl
@[simp] theorem runs_nonce' (s) : F.runs (α := Dig) (want (.nonce s)) = F.asks (.nonce s) := rfl
@[simp] theorem runs_seeds (s th) : F.runs (want (.seeds s th)) = F.asks (.seeds s th) := rfl
@[simp] theorem runs_seeds' (s th) : F.runs (α := Fin 64 → Dig) (want (.seeds s th)) = F.asks (.seeds s th) := rfl
@[simp] theorem runs_runKey (j rid) : F.runs (want (.runKey j rid)) = F.runKey j rid := rfl
@[simp] theorem runs_runKey' (j rid) : F.runs (α := Dig) (want (.runKey j rid)) = F.runKey j rid := rfl
@[simp] theorem runs_tag (j th e) : F.runs (want (.tag j th e)) = F.point (.keyed (F.key j) (.echo F.i j th e)) := rfl
@[simp] theorem runs_tag' (j th e) : F.runs (α := Mac) (want (.tag j th e)) = F.point (.keyed (F.key j) (.echo F.i j th e)) := rfl
@[simp] theorem runs_close (l v s last m) : F.runs (want (.close l v s last m)) = F.asks (.close l v s last m) := rfl
@[simp] theorem runs_close' (l v s last m) : F.runs (α := Closed) (want (.close l v s last m)) = F.asks (.close l v s last m) := rfl
@[simp] theorem runs_due (v s y) : F.runs (want (.due v s y)) = F.asks (.due v s y) := rfl
@[simp] theorem runs_due' (v s y) : F.runs (α := Bool) (want (.due v s y)) = F.asks (.due v s y) := rfl
@[simp] theorem runs_expects (v j y) : F.runs (want (.expects v j y)) = decide (y = F.markFrom .view v j) := rfl
@[simp] theorem runs_expects' (v j y) : F.runs (α := Bool) (want (.expects v j y)) = decide (y = F.markFrom .view v j) := rfl
@[simp] theorem runs_audit (rid w) : F.runs (want (.pub (.audit rid w))) = F.point (.audit rid w) := rfl
@[simp] theorem runs_audit' (rid w) : F.runs (α := MoulinHelped.Stream) (want (.pub (.audit rid w))) = F.point (.audit rid w) := rfl
@[simp] theorem runs_bindSeed (y u j c) : F.runs (want (.pub (.bindSeed y u j c))) = F.point (.bindSeed y u j c) := rfl
@[simp] theorem runs_bindSeed' (y u j c) : F.runs (α := Sealed.OnBytes.Bind) (want (.pub (.bindSeed y u j c))) = F.point (.bindSeed y u j c) := rfl
@[simp] theorem runs_bindKey (y u p) : F.runs (want (.pub (.bindKey y u p))) = F.point (.bindKey y u p) := rfl
@[simp] theorem runs_bindKey' (y u p) : F.runs (α := Sealed.OnBytes.Bind) (want (.pub (.bindKey y u p))) = F.point (.bindKey y u p) := rfl
theorem runs_handed (a : Proc G) (marks) : F.runs (a.handed F.i marks) = some (((others (taggers a.t a.depth) F.i).find? fun j =>
    !decide (marks j = F.markFrom .view a.th j)).elim .nothing .complaint, { a with live := false }) := by
  have fz {α : Type} (p : α → Bool) (l : List α) : ((l.zip (l.map p)).find? (!·.2)).map (·.1) = l.find? (!p ·) := by
    induction l with
    | nil => rfl
    | cons a l ih => simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]; cases p a <;> simp [ih]
  simp only [Proc.handed, runs_bind, runs_mapM, runs_drop]
  rw [← fz (fun j => decide (marks j = F.markFrom .view a.th j)), Option.elim_map]; rfl

/-! ## The inner step -/
/-- The streams to and from party j under the run key of the session. -/
def streamsOf (rid : Dig) (j : Party G) : PairStreams × PairStreams :=
  (F.point (.streams (F.runKey j rid) F.i j), F.point (.streams (F.runKey j rid) j F.i))
/-- The test of the tag y from party j on the entry e, on the hash old in the run f. -/
def tests (old : Dig) (f : Face G) (j : Party G) (e : Vals) (y : Mac) : Bool :=
  decide (y = F.point (.keyed (F.key j) (.echo j F.i old (F.D.wire.said f j e))))
/-- The answers to the inner steps. -/
abbrev answers (rid old : Dig) (f : Face G) := Ev.answers F.X.ora (F.streamsOf rid) (fun _ _ => 0) (F.tests old f)
/-- The tags of a message of the run f on the hash new. -/
def tagsFor (new : Dig) (f : Face G) : Response G → Party G → Mac
  | .sent b => if F.i ∈ f.echo then fun j => F.point (.keyed (F.key j) (.echo F.i j new (F.D.wire.said f F.i (b.entry j)))) else 0
  | _ => 0
theorem runs_needs (rid old f) (p : Sessions.Code G α) : F.runs (p.via (needs F.i F.D rid old f)) = Hop.eval (F.answers rid old f) p := by
  unfold runs; rw [Hop.eval_via]; congr 1; funext x
  rcases x with z | ⟨t, j, _ | _⟩ | _ | _ <;> rfl
theorem runs_inner (a : Proc G) (l : Shares G) (c old new k x) : F.runs (a.inner F.i F.D l c old new k x) =
    let y := Hop.eval (F.answers a.rid old (faceOf a.memory k)) (Sessions.step F.D.level F.i l c a.memory k x)
    ((y.1.1, F.tagsFor new (faceOf y.2 k) y.1.1), y.2) := by
  unfold Proc.inner
  rw [runs_bind, runs_needs]
  show _ = (fun y : Out G × Memory G => ((y.1.1, F.tagsFor new (faceOf y.2 k) y.1.1), y.2)) _
  generalize Hop.eval _ _ = y
  obtain ⟨⟨w, u⟩, m⟩ := y
  cases w <;> try rfl
  simp only [tagsFor]
  split_ifs <;> simp only [runs_bind, runs_each, runs_pure] <;> rfl
/-- The dithers on the reply to round 2. -/
theorem runs_coins (a : Proc G) (salt : Dig) : F.runs (a.coins F.i salt) = if a.depth = 1 ∧ F.i ∈ a.t.rounders then
    (fun _ c => ditherAt F.i (F.point (.dither (F.asks (.seeds a.source a.first) c) a.rid salt F.i c)) : Sessions.Coins G) else 0 := by
  unfold Proc.coins
  split_ifs
  · simp only [runs_bind, runs_map, runs_each]; rfl
  · rfl
end Fixed
end Refine.MoulinHelpedSealed
