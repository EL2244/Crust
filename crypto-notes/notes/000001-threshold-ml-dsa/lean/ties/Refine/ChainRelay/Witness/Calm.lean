import Refine.ChainRelay.Draw
import Refine.ChainRelay.Witness
/-!
# The draw at 17 of 25

A holder among 25 validators has the default settings and the layout of lists, with parts of 3,309 bytes as for ML-DSA-65
or, where whole lists travel, of 8 bytes. The hash is a toy with digests of 32 bytes, and the signatures are filler.
-/
namespace Refine.ChainRelay.Witness.Calm
open Aeneas Aeneas.Std Aeneas.Std.WP Result chain_relay Spec core.time.Duration

def cheap (l : Bytes) : Bytes := ((l.drop 22).take 32 ++ List.replicate 32 (byte 0)).take 32
def part (full : Bool) : ℕ := if full then 3309 else 8
def conf (full : Bool) : Conf where
  toSettings := ⟨25 * 10 ^ 6, 10 ^ 8, 2 * 10 ^ 8, 2 * 10 ^ 9, 16, 64, some 2, none, 32, 16, 4, true⟩
  layout := (⟨0, 2, 0, part full, 0⟩ : Lists).layout 25
  hash := cheap
  size := 32
  epoch := 1
  n := 25
  me := some 0
  payload := 48
  seed := List.replicate 32 (byte 0)

def frame : Bytes := [0, 25, 255, 255, 1, 0].map byte
def subject (view : ℕ) : Bytes := [1, 1, view].map byte
/-- A nullification by validators 0 to 16, of 145 bytes. -/
def list (view : ℕ) : Bytes := subject view ++ frame ++ List.replicate (17 * 8) (byte 7)
def digest (view : ℕ) : Bytes :=
  cheap (listInput (subject view) frame (List.replicate 17 ((conf false).partDigest (List.replicate 8 (byte 7)))))
/-- The holder sends three lists, these validators announce each, and these peers ask for all parts of each. -/
def events (announcers askers : List ℕ) : List Event :=
  [5, 6, 7].map (fun v => .broadcast 0 (list v)) ++
    [5, 6, 7].flatMap (fun v => announcers.map fun i => .receive 0 i (Message.announce (subject v) frame (digest v)).encode) ++
    [5, 6, 7].flatMap (fun v => askers.map fun i =>
      .receive 0 i (Message.ask (digest v) (List.replicate 16 (byte 1)) (List.replicate 3 (byte 0))).encode) ++
    [.tick (10 ^ 9)]

def calm : List Event := events (List.range' 1 16) [17]
def heard : List Event := [.receive 0 1 (Message.announce (subject 5) frame (digest 5)).encode, .tick (10 ^ 9)]
def alone : List Event := events (List.range' 1 8) (List.range' 17 8)

/-- The events are calls on a translated relay that return and give the actions out. -/
def Played (C : Conf) (events : List Event) (out : List Action) : Prop :=
  ∃ (_ : Ext) (HI : ext.Hash Unit) (calls : List Call) (s : State), Within ∧ calls.map (·.event) = events ∧
    (∀ e ∈ events, e.Small) ∧ Plays layout.Lists.Insts.Chain_relayLayoutLayout HI C calls s out

/-- The premises of Drawn are met in calm. The 16 other honest validators announce, so the price is
f = 8, and a cheater's credit pays for two whole lists and not for the third. -/
def Met : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf false) calm out ∧
  (∀ t m k, Sent (conf false) calm t m k → k.length ≤ 145) ∧
  (turns (conf false) calm).map (fun t => (t.ask.peer, (t.bill (conf false)).map (fun b => (b.price, b.repeated)),
    t.parts (conf false))) = [(17, some (8, false), 136), (17, some (8, false), 136), (17, none, 0)]

/-- The premises of the refinement are met with the layout of ML-DSA-65 lists: an announcement draws one ask of 52 bytes. -/
def Full : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf true) heard out ∧
  (conf true).layout = (toLists layout.Lists.ML_DSA_65).layout 25 ∧
  out = [.send 1 (last out)] ∧ Tagged 0x81 (digest 5) (last out) ∧ (last out).length = 52

/-- Control: beside f = 8 announcers the price is 0, no list is repeated, and eight peers draw 24 whole lists, more than the 16 + 2 · 3 lengths of
Drawn. So the premise on the price cannot be dropped. -/
def Free : Prop := System.Platform.numBits = 64 → ∃ out, Played (conf false) alone out ∧
  (∀ t m k, Sent (conf false) alone t m k → k.length ≤ 145) ∧ out.countP (·.announces []) = 3 ∧
  (turns (conf false) alone).all (fun t => (t.bill (conf false)).all fun b => b.price = 0 ∧ !b.repeated) ∧
  (25 - 1 - 8) * 145 + 2 * 145 * 3 <
    (((turns (conf false) alone).filter (·.ask.peer ∈ Finset.Ico 17 25)).map (·.parts (conf false))).sum

theorem played (hw : System.Platform.numBits = 64) (full : Bool) (E : List Event) (small : ∀ e ∈ E, e.Small)
    (e : E.map (fun x => (call x).event) = E) : Played (conf full) E (run (conf full) E).2 := by
  have big := @Rust.usize_big
  have hl : ∀ x, (cheap x).length = 32 := fun x => by simp [cheap]
  let _ : Ext := ⟨fun _ p => ok p⟩
  have w : Within := fun _ p => (spec_ok p).2 rfl
  let HI : ext.Hash Unit := ⟨ok 32#usize, fun parts => ok (.from (cheap (parts.val.map (·.val)).flatten) (by rw [hl]; omega))⟩
  let x : layout.Lists := ⟨0#usize, 2#usize, 0#usize, if full then 3309#usize else 8#usize, 0#usize⟩
  have ly := (layouts_hold hw).1 x 25#usize (by simp) (by simp) (by simp [x]) (by simp [x]) (by simp [x]) (by simp [x])
    (by cases full <;> simp [x]) (by simp [x])
  have same : (conf full).layout = (toLists x).layout (25#usize).val := by cases full <;> rfl
  have fixed : Fixed layout.Lists.Insts.Chain_relayLayoutLayout HI (conf full)
      ⟨capped (25 * 10 ^ 6), capped (10 ^ 8), capped (2 * 10 ^ 8), capped (2 * 10 ^ 9), 16#usize, 64#usize,
        some (⟨2#u32, by decide⟩ : core.num.niche_types.NonZeroU32Inner), none, 32#usize, 16#usize, 4#usize, true⟩
      x 1#u64 25#usize (some (word 0)) 48#usize (Array.repeat 32#usize (byte 0)) :=
    ⟨hw, ⟨by simp [conf], by simp [conf], hl, same ▸ ly.2.1, by simp [conf]⟩, ⟨_, ly.1, same.trans ly.2.2.2.symm⟩,
      ⟨(spec_ok _).2 rfl, fun _ => (spec_ok _).2 (by simp [conf])⟩, by
        simp [conf, toSettings, most]; exact ⟨_, rfl, rfl⟩, rfl, rfl, rfl, rfl, by simp [conf]⟩
  have e' : (E.map call).map (·.event) = E := by rw [List.map_map]; exact e
  have run := runs w _ HI (conf full) (E.map call) (fun c hc => small _ (e' ▸ List.mem_map_of_mem hc)) _ _ _ _ _ _ _ fixed
  obtain ⟨r₀, e₀, -⟩ := spec_imp_exists (new_spec fixed)
  simp only [e₀, bind_tc_ok, e'] at run
  obtain ⟨⟨r, acts⟩, e₁, rep, out, -⟩ := spec_imp_exists run
  exact ⟨_, HI, _, _, w, e', small, _, _, _, _, _, _, _, r₀, r, acts, fixed, e₀, e₁, rep, out.symm⟩

def short (C : Conf) (len : ℕ) : Event → Bool
  | .broadcast t m => ((readSubject m C.payload).bind (cut C t · m [])).all (·.length ≤ len)
  | _ => true
theorem lengths {C len} {E : List Event} (h : E.all (short C len)) (t m k) (s : Sent C E t m k) : k.length ≤ len := by
  obtain ⟨mem, x, hx, hk⟩ := s
  have := List.all_eq_true.1 h _ mem
  rw [short, Option.mem_def.1 hx, Option.bind_some, hk] at this
  exact of_decide_eq_true this

set_option maxRecDepth 20000
theorem calm_small : ∀ e ∈ calm, e.Small := by decide +kernel
theorem calm_calls : calm.map (fun x => (call x).event) = calm := by decide +kernel
theorem calm_short : calm.all (short (conf false) 145) = true := by decide +kernel
theorem met : Met := fun hw => by
  refine ⟨_, played hw false calm calm_small calm_calls, lengths calm_short, ?_⟩
  decide +kernel

theorem heard_small : ∀ e ∈ heard, e.Small := by decide +kernel
theorem heard_calls : heard.map (fun x => (call x).event) = heard := by decide +kernel
theorem full : Full := fun hw => by
  refine ⟨_, played hw true heard heard_small heard_calls, by rw [(layouts_hold hw).2.2.1]; rfl, ?_, ?_, ?_⟩ <;> decide +kernel

theorem alone_small : ∀ e ∈ alone, e.Small := by decide +kernel
theorem alone_calls : alone.map (fun x => (call x).event) = alone := by decide +kernel
theorem alone_short : alone.all (short (conf false) 145) = true := by decide +kernel
theorem free : Free := fun hw => by
  refine ⟨_, played hw false alone alone_small alone_calls, lengths alone_short, ?_, ?_, ?_⟩ <;> decide +kernel

end Refine.ChainRelay.Witness.Calm
