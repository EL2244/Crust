import MoulinMajority.Sealed.Adaptive.OnBytes.Same.Proof.Values
import MoulinMajority.Sealed.Adaptive.Same.Proof.Maps
/-! # The translations have inverses, and the claims hold -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} (C : Finset (Party G)) {V : Type}

def Label.down : Label → MoulinMajority.Sealed.OnBytes.Label | .view => .view | .failed => .failed
def Raw.down : Raw → MoulinMajority.Sealed.OnBytes.Raw
  | .rid parts row => .rid parts row | .view th y row => .view th y row | .opening th ts m => .opening th ts m | .next th y => .next th y | .part y => .part y
def Listing.down (u : Listing G) : MoulinMajority.Sealed.OnBytes.Listing (G.static C) := ⟨u.of, u.common, u.row⟩
def Hashed.down : Hashed G → MoulinMajority.Sealed.OnBytes.Hashed (G.static C)
  | .rid t u => .rid (t.down C) ⟨u.of, u.parts, u.row⟩ | .view th r u => .view th (r.down C) (u.down C) | .opening th ts m => .opening th ts m
  | .next th r => .next th (r.down C) | .part h tags u => .part h tags ⟨u.sum, u.th, u.i, u.bytes⟩
def Keyed.down : Keyed G → MoulinMajority.Sealed.OnBytes.Keyed (G.static C)
  | .run rid p => .run rid p | .echo a b th e => .echo a b th e | .mark l a b v => .mark l.down a b v
def Point.down : Point G → MoulinMajority.Sealed.OnBytes.Point (G.static C)
  | .hash x => .hash x.down | .keyed k u => .keyed k (u.down C) | .draw h s => .draw h s | .nonce y i n => .nonce y i n
  | .secret y i n => .secret y i n | .seeds y th i => .seeds y th i | .streams k a b => .streams k a b | .bindKey k rid p => .bindKey k rid p
  | .bindSeed y u i c => .bindSeed y u i c | .dither y rid salt i c => .dither y rid salt i c
  | .markHash v a b y => .markHash v a b y | .cover l y v i => .cover l.down y v i | .audit rid y => .audit rid y
def Want.down : Want G → MoulinMajority.Sealed.OnBytes.Want (G.static C)
  | .ora z => .ora z | .hash x => .hash (x.down C) | .pub x => .pub (x.down C) | .nonce s => .nonce s | .seeds s th => .seeds s th
  | .runKey j rid => .runKey j rid | .tag j th e => .tag j th e | .check j th e y => .check j th e y
  | .close l v s last m => .close l.down v s last m | .due v s y => .due v s y | .expects v j y => .expects v j y
def Face.down (f : Face G) : MoulinMajority.Sealed.OnBytes.Face (G.static C) := ⟨f.task.down C, f.past.map (·.down C), f.step.down, f.echo, f.lists, f.spread⟩
def Input.down : Input G V → MoulinMajority.Sealed.OnBytes.Input (G.static C) V
  | .first u l => .first u (l.down C) | .reply r h tags sum l y => .reply (r.down C) h tags sum (l.down C) y | .handed y => .handed y | .stop => .stop
  | .sign k r => .sign k (downRequest C r) | .online k l tags => .online k l tags | .drop => .drop | .spoil k => .spoil k | .pass => .pass
def Feed.down : Feed → MoulinMajority.Sealed.OnBytes.Feed
  | .reply y => .reply y | .handed y => .handed y | .stop => .stop | .sign k y => .sign k y | .online k y => .online k y
def Order.down : Order G V → MoulinMajority.Sealed.OnBytes.Order (G.static C) V
  | .start p t s parts => .start p (t.down C) s parts | .copy p p' => .copy p p' | .give p x => .give p (x.down C) | .feed p y => .feed p y.down
def Bid.down : Bid → MoulinMajority.Sealed.OnBytes.Bid
  | .open p task period seed => .open p task period seed | .copy p p' => .copy p p' | .feed p y => .feed p y.down
def Word.down : Word G → MoulinMajority.Sealed.OnBytes.Word (G.static C)
  | .nothing => .nothing | .nonce u => .nonce u | .deal b u v => .deal (b.down C) u v | .sealed y => .sealed y | .complaint j => .complaint j
  | .clear b tags => .clear (b.down C) tags | .octets m => .octets m
def downStore (s : Store G) : MoulinMajority.Sealed.OnBytes.Store (G.static C) := (s.1.map fun y => (y.1, y.2.1.down, y.2.2), s.2)
def downWord (y : Said G) : MoulinMajority.Sealed.OnBytes.Said (G.static C) := (y.1.down C, y.2.map fun z => (z.1.down C, z.2))
def downBidden : Command (types G V) ⊕ Bid → Command (oldTypes C V) ⊕ MoulinMajority.Sealed.OnBytes.Bid := Sum.map (downCommand C) (·.down)
/-- The value at a point, up. -/
def upValue {C : Finset (Party G)} : (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) → x.Ans → x.up.Ans
  | .streams .., y => fun u => y u.down
  | .keyed _ (.run ..), y | .keyed _ (.echo ..), y | .keyed _ (.mark ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .seeds .., y
  | .bindKey .., y | .bindSeed .., y | .dither .., y | .markHash .., y | .cover .., y | .audit .., y => y
/-- The wire of the copy for a static wire, and the static wire for a wire of the copy. -/
def _root_.MoulinMajority.Sealed.OnBytes.Wire.up {C : Finset (Party G)} (W : MoulinMajority.Sealed.OnBytes.Wire (G.static C)) : Wire G where
  size t i past := W.size (t.down C) i (past.map (·.down C))
  code t i past y := W.code (t.down C) i (past.map (·.down C)) (y.1.down C, y.2)
  fits _ _ _ := W.fits ..
  task l parts := (W.task (l.map (·.down)) parts).map (·.up)
  nonces t := W.nonces (t.down C)
  word t := W.word (t.down C)
  common t d rid u y := (W.common (t.down C) d rid u y).map (·.up)
  own t := W.own (t.down C)
  tagged f := W.tagged (f.down C)
  untagged := W.untagged
  entries f := W.entries (f.down C)
  listed f := W.listed (f.down C)
  unlisted t := W.unlisted (t.down C)
  dealt f i b := W.dealt (f.down C) i (b.down C)
  clear f i b := W.clear (f.down C) i (b.down C)
def Wire.down (W : Wire G) : MoulinMajority.Sealed.OnBytes.Wire (G.static C) where
  size t i past := W.size t.up i (past.map (·.up))
  code t i past y := W.code t.up i (past.map (·.up)) (y.1.up, y.2)
  fits _ _ _ := W.fits ..
  task l parts := (W.task (l.map (·.up)) parts).map (·.down C)
  nonces t := W.nonces t.up
  word t := W.word t.up
  common t d rid u y := (W.common t.up d rid u y).map (·.down C)
  own t := W.own t.up
  tagged f := W.tagged f.up
  untagged := W.untagged
  entries f := W.entries f.up
  listed f := W.listed f.up
  unlisted t := W.unlisted t.up
  dealt f i b := W.dealt f.up i b.up
  clear f i b := W.clear f.up i b.up
variable {C}
@[simp] theorem face_down_up (f : MoulinMajority.Sealed.OnBytes.Face (G.static C)) : f.up.down C = f := by cases f; simp [Face.down, MoulinMajority.Sealed.OnBytes.Face.up, comp_def]
theorem wires_up (W : MoulinMajority.Sealed.OnBytes.Wire (G.static C)) : WiresMatch W W.up := by
  refine ⟨fun t i past y => ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · have (t' past') (e : t' = t) (e' : past' = past) : List.ofFn (W.code t' i past' y) = List.ofFn (W.code t i past y) := by subst e e'; rfl
    exact this _ _ (task_down_up t) (by simp [comp_def])
  all_goals simp [MoulinMajority.Sealed.OnBytes.Wire.up, comp_def]
theorem wires_down (W : Wire G) : WiresMatch (W.down C) W := by
  refine ⟨fun _ _ _ _ => rfl, ?_, fun _ => rfl, fun _ => rfl, ?_, fun _ => rfl, fun _ => rfl, rfl, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  all_goals simp [Wire.down, comp_def]

@[simp] theorem label_down_up (l : MoulinMajority.Sealed.OnBytes.Label) : l.up.down = l := by cases l <;> rfl
@[simp] theorem label_up_down (l : Label) : l.down.up = l := by cases l <;> rfl
@[simp] theorem raw_down_up (x : MoulinMajority.Sealed.OnBytes.Raw) : x.up.down = x := by cases x <;> rfl
@[simp] theorem raw_up_down (x : Raw) : x.down.up = x := by cases x <;> rfl
@[simp] theorem listing_down_up (x : MoulinMajority.Sealed.OnBytes.Listing (G.static C)) : x.up.down C = x := rfl
@[simp] theorem listing_up_down (x : Listing G) : (x.down C).up = x := rfl
@[simp] theorem hashed_down_up (x : MoulinMajority.Sealed.OnBytes.Hashed (G.static C)) : x.up.down C = x := by cases x <;> simp [Hashed.down, MoulinMajority.Sealed.OnBytes.Hashed.up]
@[simp] theorem hashed_up_down (x : Hashed G) : (x.down C).up = x := by cases x <;> simp [Hashed.down, MoulinMajority.Sealed.OnBytes.Hashed.up]
@[simp] theorem keyed_down_up (x : MoulinMajority.Sealed.OnBytes.Keyed (G.static C)) : x.up.down C = x := by cases x <;> simp [Keyed.down, MoulinMajority.Sealed.OnBytes.Keyed.up]
@[simp] theorem keyed_up_down (x : Keyed G) : (x.down C).up = x := by cases x <;> simp [Keyed.down, MoulinMajority.Sealed.OnBytes.Keyed.up]
@[simp] theorem point_down_up (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : x.up.down C = x := by cases x <;> simp [Point.down, MoulinMajority.Sealed.OnBytes.Point.up]
@[simp] theorem point_up_down (x : Point G) : (x.down C).up = x := by cases x <;> simp [Point.down, MoulinMajority.Sealed.OnBytes.Point.up]
@[simp] theorem want_down_up (x : MoulinMajority.Sealed.OnBytes.Want (G.static C)) : x.up.down C = x := by cases x <;> simp [Want.down, MoulinMajority.Sealed.OnBytes.Want.up]
@[simp] theorem want_up_down (x : Want G) : (x.down C).up = x := by cases x <;> simp [Want.down, MoulinMajority.Sealed.OnBytes.Want.up]
@[simp] theorem input_down_up (x : MoulinMajority.Sealed.OnBytes.Input (G.static C) V) : x.up.down C = x := by cases x <;> simp [Input.down, MoulinMajority.Sealed.OnBytes.Input.up]
@[simp] theorem input_up_down (x : Input G V) : (x.down C).up = x := by cases x <;> simp [Input.down, MoulinMajority.Sealed.OnBytes.Input.up]
@[simp] theorem feed_down_up (x : MoulinMajority.Sealed.OnBytes.Feed) : x.up.down = x := by cases x <;> rfl
@[simp] theorem feed_up_down (x : Feed) : x.down.up = x := by cases x <;> rfl
@[simp] theorem order_down_up (x : MoulinMajority.Sealed.OnBytes.Order (G.static C) V) : x.up.down C = x := by cases x <;> simp [Order.down, MoulinMajority.Sealed.OnBytes.Order.up]
@[simp] theorem order_up_down (x : Order G V) : (x.down C).up = x := by cases x <;> simp [Order.down, MoulinMajority.Sealed.OnBytes.Order.up]
@[simp] theorem bid_down_up (x : MoulinMajority.Sealed.OnBytes.Bid) : x.up.down = x := by cases x <;> simp [Bid.down, MoulinMajority.Sealed.OnBytes.Bid.up]
@[simp] theorem bid_up_down (x : Bid) : x.down.up = x := by cases x <;> simp [Bid.down, MoulinMajority.Sealed.OnBytes.Bid.up]
@[simp] theorem word_down_up (x : MoulinMajority.Sealed.OnBytes.Word (G.static C)) : x.up.down C = x := by cases x <;> simp [Word.down, MoulinMajority.Sealed.OnBytes.Word.up]
@[simp] theorem word_up_down (x : Word G) : (x.down C).up = x := by cases x <;> rfl
@[simp] theorem store_down_up (s : MoulinMajority.Sealed.OnBytes.Store (G.static C)) : downStore C (upStore s) = s := by simp [upStore, downStore, upKept, comp_def]
@[simp] theorem store_up_down (s : Store G) : upStore (downStore C s) = s := by simp [upStore, downStore, upKept, comp_def]
@[simp] theorem said_down_up (y : MoulinMajority.Sealed.OnBytes.Said (G.static C)) : downWord C (upWord y) = y := by simp [upWord, downWord, comp_def]
@[simp] theorem said_up_down (y : Said G) : upWord (downWord C y) = y := by simp [upWord, downWord, comp_def]
@[simp] theorem bidden_down_up (x : Command (oldTypes C V) ⊕ MoulinMajority.Sealed.OnBytes.Bid) : downBidden C (upBidden x) = x := by cases x <;> simp [upBidden, downBidden]
@[simp] theorem bidden_up_down (x : Command (types G V) ⊕ Bid) : upBidden (downBidden C x) = x := by cases x <;> simp [upBidden, downBidden]
@[simp] theorem value_down_up (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) (y) : downPoint x (upValue x y) = y := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact funext fun u => congrArg y (use_down_up u)
@[simp] theorem value_up_down (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) (y) : upValue x (downPoint x y) = y := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact funext fun u => congrArg y (use_up_down u)
theorem point_bijective (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : Bijective (downPoint x) := bijective_iff_has_inverse.2 ⟨upValue x, value_up_down x, value_down_up x⟩
theorem downPoint_law (x : MoulinMajority.Sealed.OnBytes.Point (G.static C)) : x.up.law.map (downPoint x) = x.law := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | ⟨k, a, b⟩ | _ | _ | _ | _ | _ | _
  case streams => exact unif_map_equiv (α := PairStreams) (β := MoulinMajority.PairStreams) (Equiv.ofBijective _ (point_bijective (.streams k a b)))
  all_goals exact PMF.map_id _
theorem oneToOne_holds : OneToOne := fun G C V => by
  refine ⟨bijective_iff_has_inverse.2 ⟨Sum.map id (·.down C), fun z => ?_, fun z => ?_⟩, fun z => ?_,
    bijective_iff_has_inverse.2 ⟨Sum.map id (Sum.map id (·.down C)), fun z => ?_, fun z => ?_⟩, fun z => ?_,
    bijective_iff_has_inverse.2 ⟨(·.down C), want_down_up, want_up_down⟩, fun x => ?_,
    bijective_iff_has_inverse.2 ⟨Sum.map (downCommand C) (·.down C), fun z => ?_, fun z => ?_⟩,
    bijective_iff_has_inverse.2 ⟨downBidden C, bidden_down_up, bidden_up_down⟩,
    bijective_iff_has_inverse.2 ⟨downStore C, store_down_up, store_up_down⟩, bijective_iff_has_inverse.2 ⟨downWord C, said_down_up, said_up_down⟩⟩
  · cases z <;> simp [upOracle]
  · cases z <;> simp [upOracle]
  · cases z with
    | inl z => exact ⟨bijective_id, PMF.map_id _⟩
    | inr x => exact ⟨point_bijective x, downPoint_law x⟩
  · rcases z with _ | _ | _ <;> simp [upOctet]
  · rcases z with _ | _ | _ <;> simp [upOctet]
  · rcases z with _ | _ | x
    exacts [⟨bijective_id, PMF.map_id _⟩, ⟨bijective_id, PMF.map_id _⟩, ⟨point_bijective x, downPoint_law x⟩]
  · cases x with
    | pub x => exact point_bijective x
    | _ => exact bijective_id
  · cases z <;> simp [upGiven]
  · cases z <;> simp [upGiven]
theorem formsMatch_holds : FormsMatch := fun _ C _ =>
  ⟨fun D driver => ⟨⟨driver, fun l => D.level (l.map (·.up)), D.wire.down C⟩, rfl, fun _ => rfl, wires_down _⟩,
    fun D driver => ⟨⟨driver, fun l => D.level (l.map (·.down)), D.wire.up⟩, rfl, fun l => by simp [comp_def], wires_up _⟩⟩
theorem lifted_same {α : Type} (p : Moulin.Proof.Box.X α) : Carries (upOracle (C := C)) downOracle id (p.via fun z => .ask (.inl z) .ret) (p.via fun z => .ask (.inl z) .ret) :=
  .same p fun _ => ⟨rfl⟩
theorem on_same {α α' : Type} {f : α → α'} {p p'} (h : Carries (upOracle (C := C)) downOracle f p p') :
    Carries (Sum.map upOracle id) (downCall downOracle) f (onOracles p) (onOracles p') := h.via fun _ => ⟨rfl⟩
theorem sameSteps_holds : SameSteps := fun _ _ _ _ _ h => by
  refine ⟨rfl, fun i l d x => (desk_same h i l d x).out, fun i k e x => (real_same i k e x).out, fun i n x s => ⟨Carries.out ?_, ?_⟩,
    fun _ _ _ _ _ => (lifted_same _).out⟩
  · exact on_same ((played_same h i s.1.1 s.1.2.1 s.1.2.2 s.2 x).map fun _ => rfl)
  · refine leaves_on (fun _ => ?_) _; rfl
theorem sameRuns_holds : SameRuns := fun _ _ _ _ _ h i l xs => by
  refine Carries.out ?_
  induction xs with
  | nil => exact .pure rfl
  | cons x xs ih => exact ih.bind fun y => (desk_same h i l y.2 x).bind fun _ => .pure rfl
theorem settingsMatch_holds : SettingsMatch := fun _ _ _ => ⟨static_matches, fun N driver =>
  ⟨⟨driver, fun l => N.level (l.map (·.down)), N.home, N.committee, fun key => N.name key.down⟩, rfl, by simp [Setting.static, comp_def]⟩⟩
theorem leaves_bind {Q α β : Type} {R : Q → Type} {P : β → Prop} {k : α → Prog Q R β} (h : ∀ a, Leaves P (k a)) (p : Prog Q R α) : Leaves P (p >>= k) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem verify_same (N : Setting G V) (driver) {α : Type} (p : Moulin.Proof.Box.X α) : Carries (upOctet (C := C)) downOctet id
    ((p.via fun z => (.ask (.inl z) .ret : Prog (MoulinMajority.Sealed.OnBytes.Oracle (G.static C)) (MoulinMajority.Sealed.OnBytes.Oracle.Ans _) _)).via (N.static C driver).oracle)
    ((p.via fun z => (.ask (.inl z) .ret : Prog (Oracle G) (Oracle.Ans G) _)).via N.oracle) := by
  induction p with
  | ret a => exact .pure rfl
  | draw d k ih => exact ⟨congrArg (Prog.draw d) (funext fun b => (ih b).1)⟩
  | ask x k ih => exact ⟨congrArg (Prog.ask _) (funext fun b => (ih b).1)⟩
theorem sameBytes_holds : SameBytes := fun _ _ _ N driver => by
  refine ⟨value_same N driver, fun pub b => (order_same N driver pub b).out, fun i n x s => ⟨bytes_step_same N driver i n x s, ?_⟩,
    fun _ _ _ _ _ => (verify_same N driver _).out⟩
  show Leaves _ (onOracles _)
  rw [onOracles, Hop.via_bind]
  exact leaves_bind (fun o => leaves_on (fun _ => by rfl) _) _
theorem sameByteRuns_holds : SameByteRuns := fun _ _ _ N driver i store xs => by
  induction xs with
  | nil => exact .of (.pure rfl)
  | cons x xs ih => exact ih.bind fun y => (bytes_step_same N driver i 0 x y.2).bind fun _ => .of (.pure rfl)
end MoulinMajority.Adaptive.Sealed.OnBytes
