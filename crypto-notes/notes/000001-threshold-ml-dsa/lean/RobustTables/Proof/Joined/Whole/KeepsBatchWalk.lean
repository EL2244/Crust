import RobustTables.Proof.Joined.Whole.Below

/-! # What a call of the batches does to the runs of the parties -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]
open RobustTables.Ahead (Ends)
open RobustTools (Extra)
open Leaves.Steadily (ends_then ends_map ends_ite ends_elim ends_commits ends_latches put_ne)
namespace Walk
section General
variable {G : SeedEngine.Setting} [G.Chosen] {E : Extra G} (X : G.Profile)

/-- Streams stay, and each run keeps its request and its view. -/
structure Same (x x' : E.Held) : Prop where
  hid : x'.hid = x.hid
  known : x'.known = x.known
  runs : ∀ j n v', x'.runs j n = some v' → ∃ v, x.runs j n = some v ∧ v'.req = v.req ∧ v'.view = v.view
theorem Same.refl (x : E.Held) : Same x x := ⟨rfl, rfl, fun _ _ v e => ⟨v, e, rfl, rfl⟩⟩
theorem same_put {x : E.Held} {i n v v'} (e : x.runs i n = some v) (a : v'.req = v.req) (b : v'.view = v.view) :
    Same x { x with runs := Setting.put x.runs i n (some v') } := by
  refine ⟨rfl, rfl, fun j k w c => ?_⟩
  by_cases d : (j, k) = (i, n)
  · cases d
    obtain rfl := Option.some.inj ((Leaves.Steadily.put_self ..).symm.trans c)
    exact ⟨v, e, a, b⟩
  · exact ⟨w, (put_ne _ _ d).symm.trans c, rfl, rfl⟩
/-- The view has taken the string e. -/
def Took (P : G.Program) (v : G.View) (e : G.Str) (w : G.View) : Prop :=
  ∃ m y, X.read P (v.len + 1) e = some m ∧ w = ⟨v.rid, v.steps ++ [y]⟩ ∧ y.1.e = P.keep (v.len + 1) m
/-- The answer holds a message or a commit. -/
def Loud : E.Answer → Prop | .round .. | .commit _ => True | _ => False
/-- What a call does. -/
def Does (x : E.Held) : E.Ask → E.Answer → E.Held → Prop
  | .fix k k', _, x' => x' = { x with known := some (x.known.getD (k, k')) }
  | .start i t _, y, x' => (y = .refused ∧ x' = x) ∨ ∃ rid h v, y = .started rid h ∧ X.parse t = some v.req ∧ v.view = ⟨rid, []⟩ ∧
      x'.hid = x.hid ∧ x'.known = x.known ∧ x'.runs = Setting.put x.runs i (x.count i) (some v)
  | .reply i n e, y, x' => (¬ Loud y ∧ Same x x') ∨ (Loud y ∧ ∃ v v', x.runs i n = some v ∧ v'.req = v.req ∧ Took X v.req.prog v.view e v'.view ∧
      x'.hid = x.hid ∧ x'.known = x.known ∧ x'.runs = Setting.put x.runs i n (some v'))
  | _, _, x' => Same x x'

theorem ends_send (L : G.Live) (t j y) : Ends (fun o => o.2.req = L.req ∧ o.2.view = L.view) (L.send X t j y) := by
  unfold Live.send
  dsimp only
  refine ends_ite (fun _ => ends_ite (fun _ => ends_then fun _ => ?_) fun _ => ?_) fun _ => ?_
  all_goals exact And.intro rfl rfl
theorem ends_speaks (L : G.Live) (t j) : Ends (fun o => o.2.req = L.req ∧ o.2.view = L.view) (Extra.speaks (E := E) X L t j) :=
  ends_ite (fun _ => Ends.map (ends_send X L t j _)) fun _ => ⟨rfl, rfl⟩
theorem ends_advance (P : G.Program) (j v s e) : Ends (fun o => ∀ w, o = some w → Took X P v e w) (advance call X P j v s e) := by
  unfold advance
  dsimp only
  cases h : X.read P (v.len + 1) e with
  | none => exact nofun
  | some m =>
    refine ends_ite (fun _ => nofun) fun _ => ends_then fun a => ?_
    repeat' first | refine ends_ite (fun _ => ?_) fun _ => ?_ | refine ends_then fun _ => ?_
    all_goals
      intro w c
      split_ifs at c
      exact ⟨m, _, h, (Option.some.inj c).symm, rfl⟩
theorem ends_hears (L : G.Live) (t j e) : Ends (fun o => o.2.req = L.req ∧ match o.1 with
    | none => o.2.view = L.view | some _ => Took X L.req.prog L.view e o.2.view) (Extra.hears (E := E) X L t j e) := by
  refine (ends_advance X _ j _ _ e).bind ?_
  rintro (_ | w) h
  · exact ⟨rfl, rfl⟩
  · exact Ends.map ((ends_speaks X _ t j).mono fun o c => ⟨c.1, c.2 ▸ h w rfl⟩)
variable {Q : Type} {R : Q → Type} (hash : (z : G.Hash) → Prog Q R (Setting.Hash.Ans G z)) (hash' : E.Hash → Prog Q R G.Dg)
theorem ends_go (i n) (x : E.Held) : Ends (fun r => Same x r.2) ((Extra.parties X hash).go i n x) :=
  ends_elim (fun _ => .refl x) fun L e => Ends.map (((ends_speaks X L _ i).via hash).mono fun _ c => same_put e c.1 c.2)
theorem ends_reply (i n e) (x : E.Held) : Ends (fun r => match r.1 with
    | none => Same x r.2
    | some _ => ∃ v v', x.runs i n = some v ∧ v'.req = v.req ∧ Took X v.req.prog v.view e v'.view ∧
        r.2.hid = x.hid ∧ r.2.known = x.known ∧ r.2.runs = Setting.put x.runs i n (some v')) ((Extra.parties X hash).reply i n e x) := by
  refine ends_elim (fun _ => Same.refl x) fun L c => Ends.map (((ends_hears X L _ i e).via hash).mono ?_)
  rintro ⟨_ | w, v'⟩ ⟨a, b⟩
  · exact same_put c a b
  · exact ⟨L, v', c, a, b, rfl, rfl, rfl⟩
theorem ends_does (m : E.Mem) (x : E.Held) (a : E.Ask) :
    Ends (fun r => Does X x a r.1 r.2.2) (Extra.front X hash hash' (Extra.parties X hash) False (.inr a) (m, x)) := by
  have same := Same.refl x
  cases a with
  | fix k k' => exact rfl
  | draw i => exact Ends.map (ends_ite (fun _ => ends_map fun _ => ⟨rfl, rfl, same.runs⟩) fun _ => same)
  | start i t priv =>
    simp only [Extra.front, Extra.parties]
    cases c : X.parse t with
    | none => exact .inl ⟨rfl, rfl⟩
    | some y =>
      dsimp only
      split_ifs
      · rw [LawfulMonad.bind_assoc]
        refine ends_then fun rid => Ends.map ((ends_commits X hash hash' m i _ false _ _).mono ?_)
        rintro ⟨h, m', x'⟩ ⟨-, rfl⟩
        exact .inr ⟨rid, h, _, rfl, c, rfl, rfl, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl⟩
  | root i n ρ => exact ends_elim (fun _ => same) fun u _ => ends_ite (fun _ => same) fun _ => same
  | list i n l =>
    exact ends_elim (fun _ => same) fun u _ => ends_ite (fun _ => ends_then fun r => ends_ite (fun _ => same) fun _ => ends_ite (fun _ => same) fun _ =>
      ends_ite (fun _ => ends_map fun _ => same) fun _ => ends_then fun h => (ends_go X hash i n x).bind fun _ c => c) fun _ => same
  | reply i n t =>
    have quiet {y : E.Answer} (h : ¬ Loud y) : Does X x (.reply i n t) y x := .inl ⟨h, same⟩
    refine ends_elim (fun _ => quiet id) fun u _ => ends_ite (fun _ => ends_ite (fun _ => quiet id) fun _ => (ends_reply X hash i n t x).bind ?_) fun _ => quiet id
    rintro ⟨_ | ⟨v, _ | g⟩, x'⟩ c
    · exact .inl ⟨id, c⟩
    · refine Ends.map ((ends_commits X hash hash' m i n true _ x').mono ?_)
      rintro ⟨h, m', x''⟩ ⟨-, rfl⟩
      exact .inr ⟨trivial, c⟩
    · exact .inr ⟨trivial, c⟩
  | ready i n pre =>
    refine ends_elim (fun _ => same) fun u _ => ends_ite (fun _ => ends_then fun r => ends_ite (fun _ => ?_) fun _ => same) fun _ => same
    show Same x ((x.runs i n).elim x _)
    cases x.runs i n
    exacts [same, ⟨rfl, rfl, same.runs⟩]
  | «open» i n => exact ends_elim (fun _ => same) fun u _ => ends_ite (fun _ => same) fun _ => same
  | pads i n r => exact ends_elim (fun _ => same) fun u _ => ends_ite (fun _ => same) fun _ => same
  | entry i n => exact ends_elim (fun _ => same) fun u _ => ends_ite (fun _ => same) fun _ => same
  | result i n => exact same
end General

theorem ends_fixed {Q α : Type} {R : Q → Type} {P : α → Prop} {q : Prog Q R α} (h : Ends P q) (g : (z : Q) → R z) : ∀ r ∈ (fixed g q).support, P r := fun r hr => by
  rw [fixed_eq_lawWith] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact h.law _ _ y hy
variable {Z : Setup E J} {a : Under E J} {e : Eng E}
/-- The count of salts after a call. -/
def counted (e : Eng E) : E.Ask → E.Answer → p.Party → ℕ
  | .draw j, .salt (some _) => update e.2.count j (e.2.count j + 1)
  | _, _ => e.2.count
/-- The outcomes of a call of the batches. -/
theorem mem_ask (s : Leaves.Steadily.Sound e.1 e.2) {c : E.Ask} {r} (hr : r ∈ (lawWith (engine Z a) (lift ((ports E).ask (.inr c))) e).support) :
    Leaves.Steadily.Sound r.2.1 r.2.2 ∧ r.2.2.count = counted e c r.1 ∧ Does Z.X.profile e.2 c r.1 r.2.2 := by
  rw [engine_ask] at hr
  obtain ⟨⟨u, v⟩, w⟩ := ends_fixed ((Leaves.Steadily.ends_ask Z.X.profile _ _ s c).and (ends_does Z.X.profile _ _ e.1 e.2 c)) _ r hr
  obtain ⟨T, -⟩ := (E.beside (F.setting C C').oracle).start.support_nonempty
  have tells := (v T T).2
  refine ⟨u, ?_, w⟩
  by_cases d : ∃ j, c = .draw j
  · obtain ⟨j, rfl⟩ := d
    refine (tells.drawn j rfl).trans ?_
    rcases r with ⟨y, r⟩
    cases y with
    | salt g => cases g <;> rfl
    | _ => rfl
  · refine (tells.still fun j x => d ⟨j, x⟩).trans ?_
    cases c with
    | draw j => exact (d ⟨j, rfl⟩).elim
    | _ => rfl
theorem mem_hash {z} {r} (hr : r ∈ (lawWith (engine Z a) (lift ((ports E).ask (.inl z))) e).support) : r.2 = e := by
  rw [engine_ask] at hr
  have h : Ends (fun r => r.2 = e) (Leaves.parties E Z.X.profile (.inl z) e) := by rcases z with z | z <;> exact ends_map fun _ => rfl
  exact ends_fixed h _ r hr
end Walk

end RobustTables.Whole.Knit.Hop
