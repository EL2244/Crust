import Gyre.Async.Links.Proof.Top
import Gyre.Async.Witness.Digests.Run
import Gyre.Async.Witness.Digests.Tag
/-! # A hello over frames: under a code that holds it, and under one that does not -/
open Gyre.Async.Game Common Adaptive.Records Adaptive.Records.Net
noncomputable section
namespace Gyre.Async.Links.Witness
open Gyre.Async.Arith Gyre.Async.Base Gyre.Async.Digests Gyre.Async.Digests.Wit Gyre.Async.Claim Gyre.Async.JoinRun Gyre.Async.Base.Ctl Classical
open scoped ENNReal

/-- The code that writes a message of the list F as its place in F. -/
abbrev listing {L : Type} {G : Arena L} (F : List (Msg ℕ (V L))) (ok : G.A → Bool) : Code G where
  Hd := Unit
  Body _ := ZMod (F.length + 1)
  head _ _ _ := ()
  enc _ m := (F.idxOf m : ℕ)
  dec _ b := F[b.val]?
  admits := ok
abbrev four : Game.Setup K48 := encryptSetup fun _ => 0
variable [Fintype K48] {H : Bytes → Common.Out} {Ex : Game.Rho → Arith.Mat}
/-- Party 0 joins a key generation and sends its hellos, and a process of party 1 starts. -/
def joins : List (Act ℕ W) := [.start 0 0, .approve 0 (.committee r4), .approve 0 job, .read 0 0 (.opn keygen),
  .loc 0 (.join keygen), .start 1 0]
/-- The code that numbers the messages of F and admits these actions. -/
abbrev code (H Ex) (F : List (Msg ℕ W)) : Code (digests four H Ex) := listing F (· ∈ joins)
variable {κ : Code (digests four H Ex)} {last : Last (digests four H Ex)} {F : List (Msg ℕ W)}
def script {β : Type} (k : Prog (net κ).Ideal (Ideal.Reply _) β) :
    List (Act ℕ W) → Prog (net κ).Ideal (Ideal.Reply _) β
  | [] => k
  | a :: as => .ask (.pub (.act a)) fun _ => script k as
/-- It delivers the first hello, and says whether the process took a step. -/
def greeter : OnFrames κ := fun _ => script (.ask (.arrive 1 0) fun r =>
  .ret ⟨if r.join.isSome then [1] else [], [], 0, fun _ => false⟩) joins
abbrev took : Last (digests four H Ex) := fun _ _ f => f.msg = [1]
abbrev missed : Last (digests four H Ex) := fun _ _ f => f.msg = []
/-- The premises on setup and code hold, and messages have a format. -/
def Set : Prop := (∀ H Ex F, Ready (code H Ex F) 38 0 6) ∧ Nonempty (Format K48)
/-- Under a code that holds the hellos, the first one arrives over frames, and no misfit occurs. -/
def Arrives : Prop := ∀ H Ex S, let κ := code H Ex (hails.map (·.x.2))
  (world _ took S).Pr ((net κ).ideal greeter) = 1 ∧
  ∀ 𝒜 η, Plays η 𝒜 (translate (greeter (κ := κ))) → chance _ (Misfit κ) S 𝒜 ≤ η
/-- Under a code that holds nothing, the hello is lost over frames and arrives in the game. So the claim fails without the
term for misfits. -/
def Lost : Prop := ∀ H Ex S, (∀ v, Law.Calls sames (greeter (κ := code H Ex []) v) 0) ∧
  (world _ missed S).Pr ((net (code H Ex [])).ideal greeter) = 1 ∧
  ∀ 𝒜 η, Plays η 𝒜 (translate (greeter (κ := code H Ex []))) → chance _ missed S 𝒜 ≤ η
def Claim : Prop := Set ∧ Arrives ∧ Lost

theorem listing_fits {L : Type} {G : Arena L} {F : List (Msg ℕ (V L))} {ok : G.A → Bool} {m} (h : m ∈ F) (a) :
    (listing F ok).dec a ((listing F ok).enc a m) = some m := by
  have l := List.idxOf_lt_length_of_mem h
  dsimp only
  rw [ZMod.val_natCast_of_lt (by omega), List.getElem?_eq_getElem l, List.getElem_idxOf]
deriving instance Countable for Out, Signed, Entry, Async.Step, Digest, Proof, Pay, Frame, Msg
theorem format : Nonempty (Format K48) := by
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Msg ℕ W)
  exact ⟨⟨fun m => List.replicate (f m) 0, fun l => Function.partialInv f l.length, fun m => by
    rw [List.length_replicate]; exact Function.partialInv_left hf m⟩⟩
/-- The state before the arrival. -/
def joined : State ℕ W := ⟨[heard (.joined keygen 1 [] :: m2), ⟨1, 1, true, fun _ => [], []⟩], hails, []⟩
theorem acts_of {t : Tables K48} {a σ σ'} (h0 : named four (four.hide σ).procs a = some a)
    (h1 : four.resolve t.τ t.ς σ a = some a) (h2 : (t.ctx four H).step .none a σ = some σ') (h3 : used σ' = []) :
    acts (digests four H Ex) t a σ = (some (seen four σ'), σ') := by
  have : four.move t.τ t.ς ((t.ctx four H).step .none) a σ = some σ' := by simp [Setup.move, h1, h2, Setup.Capped, h3]
  simp only [acts, reply, h0, Option.bind_some, this]; rfl
theorem joins_run (t : Tables K48) : joins.foldl (fun σ a => (acts (digests four H Ex) t a σ).2) .init = joined := by
  have e : Engine (t.ctx four H) (fun _ => t.ctx four H) .none ((t.ctx four H).step .none) := engine48 rfl rfl
  have h2 := acts_of (H := H) (Ex := Ex) (t := t) (a := .approve 0 (.committee r4)) rfl (by
    rw [Setup.resolve, if_pos]
    rw [degree_r4]; exact (congrArg (· * q ^ 4) eps_four).le) (on2 e) rfl
  simp only [joins, List.foldl_cons, List.foldl_nil, acts_of rfl rfl (on1 e) rfl, h2, acts_of rfl rfl (on3 e) rfl,
    acts_of rfl rfl (on4 e) rfl, acts_of rfl rfl (on5 e) rfl]
  rw [acts_of (σ' := joined) rfl rfl rfl rfl]
theorem first_hello : ∃ y : Sent K48, joined.net[0]? = some y ∧ y.p = 0 ∧ y.x.1 = 1 ∧ ∃ fr, y.x.2 = .frame fr := ⟨_, rfl, rfl, rfl, _, rfl⟩
theorem arrive_joined (t : Tables K48) : acts (digests four H Ex) t (.arrive 1 0) joined = (some (seen four joined), joined) :=
  acts_of rfl rfl rfl rfl
theorem unwired : ∀ a ∈ joins, ¬ (wired ((digests four H Ex).base a) ∨ ¬ (code H Ex F).admits a) := fun a m => by
  have : wired a = false := by revert a; simp [joins, wired]
  simp [this, m]
theorem left_script {β : Type} (t) (k : Prog (net κ).Ideal (Ideal.Reply _) β) (as σ) (w : ∀ a ∈ as, ¬ (wired ((digests four H Ex).base a) ∨ ¬ κ.admits a)) :
    lawWith (under (steps last) (net κ).frames) (script k as) (σ, t) =
      lawWith (under (steps last) (net κ).frames) k (as.foldl (fun σ a => (acts (digests four H Ex) t a σ).2) σ, t) := by
  induction as generalizing σ with
  | nil => rfl
  | cons a as ih =>
    have l : under (steps last) (net κ).frames (.pub (.act a)) (σ, t) = .pure ((acts (digests four H Ex) t a σ).1, (acts (digests four H Ex) t a σ).2, t) := by
      simp only [under, frames, pub, if_neg (w a List.mem_cons_self), lawWith_map, lawWith_call, PMF.pure_map, run, grow_acts digests_sound]
    rw [script, lawWith, l, PMF.pure_bind, ih _ fun b m => w b (List.mem_cons_of_mem _ m)]; rfl
theorem right_script {β : Type} (t) (k : Prog (net κ).Ideal (Ideal.Reply _) β) (as) {σ kept} (h : Holds (digests four H Ex) kept σ)
    (w : ∀ a ∈ as, ¬ (wired ((digests four H Ex).base a) ∨ ¬ κ.admits a)) :
    ∃ kept', Holds (digests four H Ex) kept' (as.foldl (fun σ a => (acts (digests four H Ex) t a σ).2) σ) ∧ lawWith (host (digests four H Ex) t) ((script k as).serve relay kept) σ =
      lawWith (host (digests four H Ex) t) (k.serve relay kept') (as.foldl (fun σ a => (acts (digests four H Ex) t a σ).2) σ) := by
  induction as generalizing σ kept with
  | nil => exact ⟨kept, h, rfl⟩
  | cons a as ih =>
    obtain ⟨k', h', e⟩ := law_move (t := t) digests_sound h a
    obtain ⟨k'', h'', e'⟩ := ih h' fun b m => w b (List.mem_cons_of_mem _ m)
    refine ⟨k'', h'', ?_⟩
    rw [script, Prog.serve, ← Prog.bind_eq, lawWith_seq, show relay (κ := κ) (.pub (.act a)) kept = move (G := digests four H Ex) a kept from if_neg (w a List.mem_cons_self), e, PMF.pure_bind, e']; rfl
theorem translated (t : Tables K48) (v) : lawWith (host (digests four H Ex) t) (translate (greeter (κ := code H Ex F)) v) .init =
    .pure (⟨[1], [], 0, fun _ => false⟩, joined) := by
  obtain ⟨k, h, e⟩ := right_script (κ := code H Ex F) t (.ask (.arrive 1 0) fun r =>
    .ret (⟨if r.join.isSome then [1] else [], [], 0, fun _ => false⟩ : Forgery)) joins (σ := .init) (kept := ([], [])) rfl unwired
  rw [joins_run] at h e
  obtain ⟨k', -, m⟩ := law_move (t := t) digests_sound h (.arrive 1 0)
  obtain ⟨y, hy, a, b, -⟩ := first_hello
  have r : relay (κ := code H Ex F) (.arrive 1 0) k = Prod.map some id <$> move (G := digests four H Ex) (.arrive 1 0) k := by
    subst h
    have e := (digests_sound (p := four) (H := H) (Ex := Ex)).ends y
    simp only [relay, List.getElem?_map, hy, Option.map_some]
    exact (if_pos ((e.2.trans b).symm ▸ rfl)).trans (if_neg ((e.1.trans a).symm ▸ (show ¬ four.cor 0 by decide)))
  rw [translate, lawWith_map, greeter, e, Prog.serve, ← Prog.bind_eq, lawWith_seq, r, lawWith_map, m, arrive_joined, PMF.pure_map,
    PMF.pure_bind]
  exact PMF.pure_map ..
theorem chance_le {S 𝒜 η} {l : Last (digests four H Ex)} (pl : Plays η 𝒜 (translate (greeter (κ := code H Ex F))))
    (n : ∀ t, ¬ l t joined ⟨[1], [], 0, fun _ => false⟩) : chance _ l S 𝒜 ≤ η := by
  have each (t : Tables K48) := pl ((digests four H Ex).input t) _ (host (digests four H Ex) t) .init {r | l t r.2 r.1}
  simp only [← mean_ind, translated (H := H) (Ex := Ex), mean_pure, ind_neg (n _), ENNReal.toReal_zero, zero_sub, abs_neg] at each
  have η0 : 0 ≤ η := (abs_nonneg _).trans (each ⟨(Classical.arbitrary _, 0, Ex), 0, 0, 0, 0⟩)
  rw [chance_eq]
  exact ENNReal.toReal_le_of_le_ofReal η0 (mean_le _ fun t _ =>
    (ENNReal.le_ofReal_iff_toReal_le (mean_ind_ne_top _ _) η0).2 ((le_abs_self _).trans (each t)))
theorem ideal_one {S} (h : ∀ (t : Tables K48) y, joined.net[0]? = some y → ∃ r σ,
      done last t ((net (code H Ex F)).take 1 0 ((code H Ex F).write ((digests four H Ex).view y) y.x.2) joined) = pure (r, σ) ∧
      last t σ ⟨if r.isSome then [1] else [], [], 0, fun _ => false⟩) :
    (world _ last S).Pr ((net (code H Ex F)).ideal greeter) = 1 := by
  rw [Env.Pr, Env.law_true]
  refine (congrArg _ ((mean_congr _ fun t _ => ?_).trans (mean_const _ 1))).trans ENNReal.toReal_one
  simp only [ideal, mean_lawWith_seq]
  obtain ⟨y, hy, a, b, -⟩ := first_hello
  obtain ⟨r, s, e, w⟩ := h t y hy
  have f : done last t ((net (code H Ex F)).frames (.arrive 1 0) joined) = pure (some r, s) := by
    simp only [frames, List.getElem?_map, hy, Option.map_some, a, b]
    rw [if_pos (show whose (digests four H Ex) _ 1 = some 1 from rfl), if_neg (by decide), done, via_map]
    exact congrArg (Prod.map some id <$> ·) e
  rw [mean_lawWith_map, lawWith_call, mean_pure, mean_lawWith_serve, greeter, left_script _ _ _ _ unwired, joins_run, lawWith, under,
    law_done, f, lawWith_pure, PMF.pure_map, PMF.pure_bind, lawWith, mean_pure, lawWith_call, mean_pure]
  exact ind_pos w
theorem witnesses : Claim := by
  refine ⟨⟨fun H Ex F => ⟨encryptSetup_ok _, blind_const 0, Nat.mul_le_mul_right _ (by norm_num), le_rfl, fun b m => ?_⟩, format⟩,
    fun H Ex S => ⟨ideal_one fun t y hy => ?_, fun 𝒜 η pl => chance_le pl fun _ ⟨y, m, _, _, n⟩ => n (listing_fits (List.mem_map_of_mem m) _)⟩,
    fun H Ex S => ⟨fun v => ?_, ideal_one fun t y hy => ⟨none, _, rfl, rfl⟩, fun 𝒜 η pl => chance_le pl fun _ => by simp⟩⟩
  · have m : b ∈ joins := by simpa using m
    simp only [joins, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have d := listing_fits (G := digests four H Ex) (F := hails.map (·.x.2)) (ok := (· ∈ joins)) (List.mem_map_of_mem (f := (·.x.2)) (List.mem_of_getElem? hy)) ()
    have a := (digests_sound (p := four) (H := H) (Ex := Ex)).arrive t joined 1 0 y hy (by cases hy; rfl)
    refine ⟨some (seen four joined), joined, ?_, rfl⟩
    change done took t (((code H Ex (hails.map (·.x.2))).dec () ((code H Ex (hails.map (·.x.2))).enc () y.x.2)).elim _ _) = _
    rw [d, Option.elim, if_neg fun n => absurd n.1 (show ¬ four.cor 0 by decide)]
    change Prog.ret (grow joined (takes (digests four H Ex) t 1 0 y.x.2 joined)) = _
    rw [show takes (digests four H Ex) t 1 0 y.x.2 joined = acts (digests four H Ex) t (.arrive 1 0) joined from by
      cases hy; exact (if_neg (show ¬ four.cor 0 by decide)).trans a.symm, grow_acts digests_sound, arrive_joined]
    rfl
  · exact ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩⟩⟩⟩
end Gyre.Async.Links.Witness
