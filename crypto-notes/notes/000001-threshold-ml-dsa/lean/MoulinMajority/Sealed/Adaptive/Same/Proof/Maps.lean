import MoulinMajority.Sealed.Adaptive.Same.Proof.Steps
/-! # The translations have inverses, and forms match -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed
open Classical Function Common Common.Threshold Common.Hop Moulin.Proof
open MoulinMajority.Adaptive.Sessions
variable {G : Setup} (C : Finset (Party G)) {V : Type}

def Label.down : Label → MoulinMajority.Sealed.Label | .view => .view | .failed => .failed
def Hashed.down : Hashed G → MoulinMajority.Sealed.Hashed (G.static C)
  | .rid t u => .rid (t.down C) u | .view th r l => .view th (r.down C) l | .opening th ts m => .opening th ts m | .next th r => .next th (r.down C)
  | .part h tags sum => .part h tags sum
def Keyed.down : Keyed G → MoulinMajority.Sealed.Keyed (G.static C)
  | .run rid p => .run rid p | .echo a b th e => .echo a b th e | .mark l a b v => .mark l.down a b v
def Point.down : Point G → MoulinMajority.Sealed.Point (G.static C)
  | .hash x => .hash (x.down C) | .keyed k u => .keyed k (u.down C) | .draw h s => .draw h s | .nonce y i n => .nonce y i n
  | .secret y i n => .secret y i n | .seeds y th i => .seeds y th i | .streams k a b => .streams k a b | .bindKey k rid p => .bindKey k rid p
  | .bindSeed y u i c => .bindSeed y u i c | .dither y rid salt i c => .dither y rid salt i c
  | .markHash v a b y => .markHash v a b y | .cover l y v i => .cover l.down y v i
def Want.down : Want G → MoulinMajority.Sealed.Want (G.static C)
  | .ora z => .ora z | .hash x => .hash (x.down C) | .pub x => .pub (x.down C) | .nonce s => .nonce s | .seeds s th => .seeds s th
  | .runKey j rid => .runKey j rid | .tag j th e => .tag j th e | .check j th e y => .check j th e y
  | .close l v s last m => .close l.down v s last m | .due v s y => .due v s y | .expects v j y => .expects v j y
def downAux : Aux G → MoulinMajority.Sessions.Aux (G.static C) | .task t => .task (t.down C) | .attempts ts => .attempts ts
def downCommittee (c : Committee (types G V)) : Committee (oldTypes C V) := ⟨c.T, c.parties, c.label⟩
def downHolding (h : Holding (types G V)) : Holding (oldTypes C V) := ⟨h.key, downCommittee C h.com⟩
def downRequest (r : Request (types G V)) : Request (oldTypes C V) := ⟨downHolding C r.share, r.signers, r.msg, downAux C r.aux⟩
def downCommand : Command (types G V) → Command (oldTypes C V)
  | .keygen c x => .keygen (downCommittee C c) (downAux C x) | .reshare h c x => .reshare (downHolding C h) (downCommittee C c) (downAux C x)
  | .sign r => .sign (downRequest C r) | .coordinate r => .coordinate (downRequest C r) | .other x => .other (downAux C x)
def Input.down : Input G V → MoulinMajority.Sealed.Input (G.static C) V
  | .first u l => .first u l | .reply r h tags sum l => .reply (r.down C) h tags sum l | .handed y => .handed y | .stop => .stop
  | .sign k r => .sign k (downRequest C r) | .online k l tags => .online k l tags
def Order.down : Order G V → MoulinMajority.Sealed.Order (G.static C) V
  | .start p t s => .start p (t.down C) s | .copy p p' => .copy p p' | .give p x => .give p (x.down C)
def Word.down : Word G → MoulinMajority.Sealed.Word (G.static C)
  | .nothing => .nothing | .nonce u => .nonce u | .deal b u v => .deal (b.down C) u v | .sealed y => .sealed y | .complaint j => .complaint j
  | .clear b tags => .clear (b.down C) tags
/-- The value at a point, up. -/
def upValue {C : Finset (Party G)} : (x : MoulinMajority.Sealed.Point (G.static C)) → x.Ans → x.up.Ans
  | .streams .., y => fun u => y u.down
  | .keyed _ (.run ..), y | .keyed _ (.echo ..), y | .keyed _ (.mark ..), y | .hash _, y | .draw .., y | .nonce .., y | .secret .., y | .seeds .., y
  | .bindKey .., y | .bindSeed .., y | .dither .., y | .markHash .., y | .cover .., y => y
/-- The form of the copy for a static form, and the static form for a form of the copy. -/
def _root_.MoulinMajority.Sealed.Form.up {C : Finset (Party G)} (D : MoulinMajority.Sealed.Form (G.static C) V) (driver : Driver G V) : Form G V :=
  ⟨driver, fun l => D.level (l.map (·.down)), fun t i past => D.wire.size (t.down C) i (past.map (·.down C)),
    fun t i past y => D.wire.code (t.down C) i (past.map (·.down C)) (y.1.down C, y.2), fun _ _ _ => D.wire.fits ..⟩
def Form.down (D : Form G V) (driver : MoulinMajority.Sessions.Driver (G.static C) V) : MoulinMajority.Sealed.Form (G.static C) V :=
  ⟨driver, fun l => D.level (l.map (·.up)), fun t i past => D.wire.size t.up i (past.map (·.up)),
    fun t i past y => D.wire.code t.up i (past.map (·.up)) (y.1.up, y.2), fun _ _ _ => D.wire.fits ..⟩
variable {C}
theorem matches_up (D : MoulinMajority.Sealed.Form (G.static C) V) (driver) : Matches D (D.up driver) := by
  refine ⟨fun l => by simp [MoulinMajority.Sealed.Form.up, comp_def], fun t i past y => ?_⟩
  have (t' past') (e : t' = t) (e' : past' = past) : List.ofFn (D.wire.code t' i past' y) = List.ofFn (D.wire.code t i past y) := by subst e e'; rfl
  exact this _ _ (task_down_up t) (by simp [comp_def])
theorem matches_down (D : Form G V) (driver) : Matches (D.down C driver) D := ⟨fun _ => rfl, fun _ _ _ _ => rfl⟩

@[simp] theorem label_down_up (l : MoulinMajority.Sealed.Label) : l.up.down = l := by cases l <;> rfl
@[simp] theorem label_up_down (l : Label) : l.down.up = l := by cases l <;> rfl
@[simp] theorem hashed_down_up (x : MoulinMajority.Sealed.Hashed (G.static C)) : x.up.down C = x := by cases x <;> simp [Hashed.down, MoulinMajority.Sealed.Hashed.up]
@[simp] theorem hashed_up_down (x : Hashed G) : (x.down C).up = x := by cases x <;> simp [Hashed.down, MoulinMajority.Sealed.Hashed.up]
@[simp] theorem keyed_down_up (x : MoulinMajority.Sealed.Keyed (G.static C)) : x.up.down C = x := by cases x <;> simp [Keyed.down, MoulinMajority.Sealed.Keyed.up]
@[simp] theorem keyed_up_down (x : Keyed G) : (x.down C).up = x := by cases x <;> simp [Keyed.down, MoulinMajority.Sealed.Keyed.up]
@[simp] theorem point_down_up (x : MoulinMajority.Sealed.Point (G.static C)) : x.up.down C = x := by cases x <;> simp [Point.down, MoulinMajority.Sealed.Point.up]
@[simp] theorem point_up_down (x : Point G) : (x.down C).up = x := by cases x <;> simp [Point.down, MoulinMajority.Sealed.Point.up]
@[simp] theorem want_down_up (x : MoulinMajority.Sealed.Want (G.static C)) : x.up.down C = x := by cases x <;> simp [Want.down, MoulinMajority.Sealed.Want.up]
@[simp] theorem want_up_down (x : Want G) : (x.down C).up = x := by cases x <;> simp [Want.down, MoulinMajority.Sealed.Want.up]
@[simp] theorem aux_down_up (x : MoulinMajority.Sessions.Aux (G.static C)) : downAux C (upAux x) = x := by cases x <;> simp [downAux, upAux]
@[simp] theorem aux_up_down (x : Aux G) : upAux (downAux C x) = x := by cases x <;> simp [downAux, upAux]
@[simp] theorem request_down_up (r : Request (oldTypes C V)) : downRequest C (upRequest r) = r := congrArg (Request.mk _ _ _) (aux_down_up _)
@[simp] theorem request_up_down (r : Request (types G V)) : upRequest (downRequest C r) = r := congrArg (Request.mk _ _ _) (aux_up_down _)
@[simp] theorem command_down_up (x : Command (oldTypes C V)) : downCommand C (upCommand x) = x := by
  cases x <;> simp only [downCommand, upCommand, aux_down_up, request_down_up] <;> rfl
@[simp] theorem command_up_down (x : Command (types G V)) : upCommand (downCommand C x) = x := by
  cases x <;> simp only [downCommand, upCommand, aux_up_down, request_up_down] <;> rfl
@[simp] theorem input_down_up (x : MoulinMajority.Sealed.Input (G.static C) V) : x.up.down C = x := by cases x <;> simp [Input.down, MoulinMajority.Sealed.Input.up]
@[simp] theorem input_up_down (x : Input G V) : (x.down C).up = x := by cases x <;> simp [Input.down, MoulinMajority.Sealed.Input.up]
@[simp] theorem order_down_up (x : MoulinMajority.Sealed.Order (G.static C) V) : x.up.down C = x := by cases x <;> simp [Order.down, MoulinMajority.Sealed.Order.up]
@[simp] theorem order_up_down (x : Order G V) : (x.down C).up = x := by cases x <;> simp [Order.down, MoulinMajority.Sealed.Order.up]
@[simp] theorem word_down_up (x : MoulinMajority.Sealed.Word (G.static C)) : x.up.down C = x := by cases x <;> simp [Word.down, MoulinMajority.Sealed.Word.up]
@[simp] theorem word_up_down (x : Word G) : (x.down C).up = x := by cases x <;> rfl
@[simp] theorem value_down_up (x : MoulinMajority.Sealed.Point (G.static C)) (y) : downPoint x (upValue x y) = y := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact funext fun u => congrArg y (use_down_up u)
@[simp] theorem value_up_down (x : MoulinMajority.Sealed.Point (G.static C)) (y) : upValue x (downPoint x y) = y := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | rfl | exact funext fun u => congrArg y (use_up_down u)
theorem point_bijective (x : MoulinMajority.Sealed.Point (G.static C)) : Bijective (downPoint x) :=
  bijective_iff_has_inverse.2 ⟨upValue x, value_up_down x, value_down_up x⟩
theorem point_law (x : MoulinMajority.Sealed.Point (G.static C)) : x.up.law.map (downPoint x) = x.law := by
  rcases x with _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | ⟨k, a, b⟩ | _ | _ | _ | _ | _
  case streams => exact unif_map_equiv (α := PairStreams) (β := MoulinMajority.PairStreams) (Equiv.ofBijective _ (point_bijective (.streams k a b)))
  all_goals exact PMF.map_id _
theorem oneToOne_holds : OneToOne := fun G C V => by
  refine ⟨bijective_iff_has_inverse.2 ⟨Sum.map id (·.down C), fun z => ?_, fun z => ?_⟩, fun z => ?_,
    bijective_iff_has_inverse.2 ⟨(·.down C), want_down_up, want_up_down⟩, fun x => ?_,
    bijective_iff_has_inverse.2 ⟨Sum.map (downCommand C) (·.down C), fun z => ?_, fun z => ?_⟩,
    bijective_iff_has_inverse.2 ⟨fun s => (s.1.map fun y => (y.1, y.2.1.down, y.2.2), s.2), fun s => ?_, fun s => ?_⟩,
    bijective_iff_has_inverse.2 ⟨fun y => (y.1.down C, y.2.map fun z => (z.1.down C, z.2)), fun y => ?_, fun y => ?_⟩⟩
  · cases z <;> simp [upOracle]
  · cases z <;> simp [upOracle]
  · cases z with
    | inl z => exact ⟨bijective_id, PMF.map_id _⟩
    | inr x => exact ⟨point_bijective x, point_law x⟩
  · cases x with
    | pub x => exact point_bijective x
    | _ => exact bijective_id
  · cases z <;> simp [upGiven]
  · cases z <;> simp [upGiven]
  · simp [upStore, upKept, comp_def]
  · simp [upStore, upKept, comp_def]
  · simp [upWord, comp_def]
  · simp [upWord, comp_def]
theorem formsMatch_holds : FormsMatch := fun _ C _ =>
  ⟨fun D driver => ⟨D.down C driver, rfl, matches_down D driver⟩, fun D driver => ⟨D.up driver, rfl, matches_up D driver⟩⟩
theorem lifted_same {α : Type} (p : Moulin.Proof.Box.X α) : Carries (upOracle (C := C)) downOracle id (p.via fun z => .ask (.inl z) .ret) (p.via fun z => .ask (.inl z) .ret) :=
  .same p fun _ => ⟨rfl⟩
theorem on_same {α α' : Type} {f : α → α'} {p p'} (h : Carries (upOracle (C := C)) downOracle f p p') : Carries upCall downCall f (onOracles p) (onOracles p') :=
  h.via fun _ => ⟨rfl⟩
theorem leaves_on {Q Q' α β : Type} {R : Q → Type} {P : β → Prop} {f : α → β} (h : ∀ a, P (f a)) (p : Prog Q R α) :
    Leaves P (onOracles (Ask := Q') (Ans := fun _ => Unit) (f <$> p)) := by
  induction p with
  | ret a => exact h a
  | draw _ _ ih => exact ih
  | ask _ _ ih => exact ih
theorem sameSteps_holds : SameSteps := fun _ _ _ _ _ h => by
  refine ⟨rfl, fun i l d x => (desk_same h i l d x).out, fun i k e x => (real_same i k e x).out, fun i n x s => ⟨Carries.out ?_, ?_⟩,
    fun _ _ _ _ _ => (lifted_same _).out⟩
  · exact on_same ((played_same h i s.1.2.1 s.1.2.2 s.1.1 s.2 x).map fun _ => rfl)
  · refine leaves_on (fun _ => ?_) _; rfl
theorem sameRuns_holds : SameRuns := fun _ _ _ _ _ h i l xs => by
  refine Carries.out ?_
  induction xs with
  | nil => exact .pure rfl
  | cons x xs ih => exact ih.bind fun y => (desk_same h i l y.2 x).bind fun _ => .pure rfl
end MoulinMajority.Adaptive.Sealed
