import AllLive.Proof.Sessions.Agree
/-! # Tokens are hidden names -/
noncomputable section
namespace AllLive.Proof
open Classical Common Common.Hop Function
variable {G : Setting}

theorem chance_stored (σ even m sharp) (A : Adversary G) :
    (stored σ even m sharp).chance A = (lazy (Low.law even) (wholeRun m σ sharp A) (fun _ => none) true).toReal := chance_on ..
/-- Ways to answer that agree at each start give one run. -/
theorem wholeRun_agree {Q : Type} {R : Q → Type} {m m' : Sim G R} (e : ∀ b, Agree m m' b b) (hm : m.Numbers) (σ sharp A) :
    wholeRun m σ sharp A = wholeRun m' σ sharp A := by
  simp only [wholeRun, play, begin, LawfulMonad.bind_assoc, pure_bind, fun b p => (e b).run hm sharp p .empty sane_start]
/-- The step on hidden names, for the code of the session games under a route. -/
theorem hide_stored {N H X : Type} {Y : X → Type} [Fintype N] [Nonempty N] [Fintype H] [∀ x, Countable (Y x)]
    (ν : (x : X) → PMF (Y x)) {tok : Token G} (ht : ∀ b g i n fr u, Law.Calls (fun _ => true) (tok b g i n fr u) 2)
    {r : (z : Low G) → Prog (Ask N H X (Low G)) (Ask.Ans Y Low.Ans) z.Ans} (one : ∀ z, Law.Calls Ask.isPub (r z) 1)
    (f : ∀ y, Law.Plain Ask.isOpen (r (.f y)) 1) (s : ∀ x, Law.Plain Ask.isOpen (r (.s x)) 1) (σ) {A : Adversary G} {v : Gains} {M : ℕ}
    (hv : v.Bounds isOra A) (hs : Sends isOra A M) : let μ : ℝ := Fintype.card H / Fintype.card N
    let p := (wholeRun (tokened tok false) σ false A).via r
    Near (world ν (Low.law false) false p) (world ν (Low.law false) true p) (v.hideX 1 (mine G M) μ)
      (v.hideE 1 (mine G M) μ + Fintype.card H ^ 2 / (2 * Fintype.card N)) := by
  have few := few_tokened ht one
  have : Nonempty (All G) := ⟨⟨⟨⟨(0, 0), 0, false⟩, eks 0, 0⟩, ⟨false, none, fun _ => none, [], []⟩, .empty⟩⟩
  rw [wholeRun_via]
  refine hide ν _ _ _ _ isOra (fun x t m => ?_) (calls_begin σ) (fun x t m => ?_) (fun _ _ => calls_final few ..) hv hs
  · rcases x with (y | x) | x
    · exact ⟨_, rfl, by simpa only [Sim.via, tokened, Common.via_call] using f y⟩
    · refine ⟨_, rfl, ?_⟩
      cases x with
      | expandA rho =>
        simp only [Sim.via, tokened, planted]
        split_ifs <;> [trivial; simpa only [Common.via_call] using s _]
      | _ => simpa only [Sim.via, tokened, planted, Common.via_call] using s _
    · cases m
  · rcases x with x | x
    · exact absurd rfl m
    · exact calls_reply few ..

/-- A call, with the answer read through a map. -/
def readAt {Q β : Type} {R : Q → Type} (y : (c : Q) × (R c → β)) : Prog Q R β := y.2 <$> call y.1

namespace Tokens
instance (u : Under G.r) : Countable u.Ans := by cases u <;> infer_instance
abbrev U (G : Setting) := Ask Dig (Fin G.qc) (Under G.r) (Low G)
abbrev W (G : Setting) := Cells Dig (Fin G.qc) (Under.Ans (r := G.r)) (Low.Ans (G := G))
def asks (a : U G) : Prog (U G) (Ask.Ans Under.Ans Low.Ans) (a.Ans Under.Ans Low.Ans) := call a
def lift : (z : Low G) → Prog (U G) (Ask.Ans Under.Ans Low.Ans) z.Ans
  | .s (.seed tk) => asks (.pub tk .seed) | .s (.nonce tk k) => asks (.pub tk (.nonce k))
  | .s (.scorePad tk lb n) => asks (.pub tk (.pad lb n)) | .s (.coin tk lb) => asks (.pub tk (.coin lb))
  | .under n u => if h : n < G.qc then asks (.sec ⟨n, h⟩ u) else asks (.other (.under n u))
  | z => asks (.other z)
/-- The cell that stands for a point, with the answer read from it. -/
def place : (z : Low G) → (c : Keyed.Cell Dig (Fin G.qc) (Under G.r) ⊕ Low G) × (W G c → z.Ans)
  | .s (.seed tk) => ⟨.inl (.base tk .seed), id⟩ | .s (.nonce tk k) => ⟨.inl (.base tk (.nonce k)), id⟩
  | .s (.scorePad tk lb n) => ⟨.inl (.base tk (.pad lb n)), id⟩ | .s (.coin tk lb) => ⟨.inl (.base tk (.coin lb)), id⟩
  | .under n u => if h : n < G.qc then ⟨.inl (.own ⟨n, h⟩ u), id⟩ else ⟨.inr (.under n u), id⟩
  | .name n => if h : n < G.qc then ⟨.inl (.name ⟨n, h⟩), id⟩ else ⟨.inr (.name n), id⟩
  | z => ⟨.inr z, id⟩
def back : Keyed.Cell Dig (Fin G.qc) (Under G.r) ⊕ Low G → Low G
  | .inl (.base tk .seed) => .s (.seed tk) | .inl (.base tk (.nonce k)) => .s (.nonce tk k)
  | .inl (.base tk (.pad lb n)) => .s (.scorePad tk lb n) | .inl (.base tk (.coin lb)) => .s (.coin tk lb)
  | .inl (.own h u) => .under h u | .inl (.name h) => .name h | .inr z => z
theorem back_place (z : Low G) : back (place z).1 = z := by
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> rfl
  all_goals first | rfl | (simp only [place]; split_ifs <;> rfl)
def renamed (z : Low G) : Prog _ (W G) z.Ans := readAt (place z)
theorem lazy_renamed (p : L G Bool) : lazy (laws (Keyed.Cell.law Under.law) (Low.law false)) (p.via renamed) (fun _ => none) =
    lazy (Low.law false) p fun _ => none := by
  refine lazy_rename _ _ _ _ (LeftInverse.injective back_place) (fun z => ?_) p
  let P (y : (c : _) × (W G c → z.Ans)) : Prop := (laws (Keyed.Cell.law Under.law) (Low.law false) y.1).map y.2 = Low.law false z
  show P (place z)
  rcases z with x | _ | _ | _ | _ | _ | _ | _
  · cases x <;> exact PMF.map_id _
  all_goals first | exact PMF.map_id _ | (rw [place]; split_ifs <;> exact PMF.map_id _)
theorem at_via (tk : Dig) (u : Under G.r) : (u.at tk).via renamed = call (R := W G) (.inl (.base tk u)) := by cases u <;> rfl
theorem agree (late : Bool) (b : Fixed G) : Agree (((tokened byCell false).via lift).via (route late))
    ((tokened (if late then byCell else byName) false).via renamed) b b := by
  have tok (gid i n fr u) (h : n < G.qc) : ((byCell b gid i n fr u).via lift).via (route late) =
      ((if late then byCell else byName) b gid i n fr u).via renamed := by
    cases late
    · simp only [byCell, byName, Common.via_call, Common.via_bind, lift, h, dif_pos, at_via, renamed, place, Bool.false_eq_true, if_false]; rfl
    · simp only [byCell, Common.via_call, lift, h, dif_pos, renamed, place, if_true]; rfl
  refine ⟨rfl, rfl, fun _ _ _ => rfl, ?_, rfl, fun gid i n _ h => ?_, rfl, fun gid i a lb _ h => ?_, fun i _ => ?_⟩
  · funext w x
    cases x with
    | expandA rho => simp only [Sim.via, tokened, planted]; split_ifs <;> rfl
    | _ => rfl
  · simp only [Sim.via, tokened, nonces, Common.via_bind, Common.via_map, Common.via_each, Common.via_sample, tok _ _ _ _ _ h]
    congr 1; funext fr; congr 1; funext o
    cases o with
    | none => rfl
    | some y => simp only [Option.elim, Common.via_bind, Common.via_each, Common.via_call, Common.via_pure, tok _ _ _ _ _ h]; rfl
  · simp only [Sim.via, tokened, Common.via_bind, Common.via_map, Common.via_each, Common.via_pure, tok _ _ _ _ _ h]
  · funext s lb k v K
    simp only [Sim.via, tokened, inner, Common.via_map, Common.via_each, Common.via_ite, pairMask]; rfl
theorem world_eq (late : Bool) (σ) (A : Adversary G) :
    world Under.law (Low.law false) late ((wholeRun (tokened byCell false) σ false A).via lift) =
      (stored σ false (tokened (if late then byCell else byName) false) false).chance A := by
  rw [world, wholeRun_via, wholeRun_via, wholeRun_agree (agree late) (((numbers_tokened ..).via _).via _), ← wholeRun_via,
    lazy_renamed, chance_stored]
end Tokens

theorem card_dig : (Fintype.card Dig : ℝ) = 2 ^ 512 := by
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, Nat.cast_pow, show ((256 : ℕ) : ℝ) = 2 ^ 8 by norm_num, ← pow_mul]
theorem hidesTokens : HidesTokens := fun G A _ _ v M hv hs σ => by
  have := hide_stored (tok := byCell) Under.law (fun _ _ _ _ _ _ => Law.calls_mono (calls_one _) one_le_two) (r := Tokens.lift (G := G))
    (fun z => by
      rcases z with x | _ | _ | _ | _ | _ | _ | _
      · cases x <;> exact calls_one _
      all_goals first | exact calls_one _ | (simp only [Tokens.lift]; split_ifs <;> exact calls_one _))
    (fun _ => ⟨rfl, one_pos, fun _ => trivial⟩) (fun x => by cases x <;> exact ⟨rfl, one_pos, fun _ => trivial⟩) σ hv hs
  simpa only [Tokens.world_eq, card_dig, Fintype.card_fin, Hidden, if_true, Bool.false_eq_true, if_false] using this
end AllLive.Proof
