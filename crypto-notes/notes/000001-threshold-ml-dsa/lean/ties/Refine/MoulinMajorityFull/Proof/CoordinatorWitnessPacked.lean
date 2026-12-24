import Refine.MoulinMajorityFull.Proof.CoordinatorWitness
import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessPackedRun
import Refine.MoulinMajorityFull.Proof.PlanWitnessPacked
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
namespace Coordinator
namespace Wt
namespace Nine
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Plan (nine nine_univ nine_ok pick_nine)

def kit : Kit nine := ⟨Witness.kem, id, 2 ^ 20⟩
theorem card_zero : #(nine.members 0) = 9 := by rw [nine_univ]; rfl
theorem kit_ok : kit.Ok := ⟨nine_ok, fun j => by show j.val + 1 ≤ #(nine.members 0); rw [card_zero]; exact j.isLt, fun _ => rfl, fun _ _ => List.length_replicate ..⟩
def hosts (n : ℕ) : Bytes := (List.range n).flatMap fun p => List.replicate 1568 (.ofNat 256 p)
def committee : Bytes := [nine.threshold 0, #(nine.members 0), Up.most (nine.params 0) + 65].map (.ofNat 256) ++ (hosts 9 ++ List.replicate 96 0)
def report : Bytes := Approvals.Report.write ⟨tables.hashed "cohort" [committee], List.replicate 64 0, key.rho, key.t, []⟩
def act : ByteBlame.CorruptReply nine := ⟨fun _ => [], univ, key, tables.hashed "cohort" [committee], List.replicate 64 0, 4,
  some ([], encode [committee, report]), false, textSearch⟩
theorem hosts_length : ∀ n, (hosts n).length = 1568 * n
  | 0 => rfl
  | n + 1 => by
    rw [hosts, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append, List.length_replicate]
    exact congrArg (· + 1568) (hosts_length n)
theorem host_at (r : Bytes) : ∀ n p, p < n → ((hosts n ++ r).drop (1568 * p)).take 1568 = List.replicate 1568 (.ofNat 256 p)
  | n + 1, p, u => by
    rw [hosts, List.range_succ, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
    rcases Nat.lt_succ_iff_lt_or_eq.1 u with u | rfl
    · exact host_at _ n p u
    · erw [List.drop_left' (hosts_length p)]
      rw [ List.take_left' (List.length_replicate ..)]
theorem laid : Laid nine 0 committee := by
  refine ⟨List.take_left' rfl, by rw [committee, List.length_append, List.length_append, hosts_length, card_zero]; simp, ?_⟩
  rw [card_zero, List.map_congr_left (g := fun p => List.replicate 1568 (Fin.ofNat 256 p)) fun p m => by
    rw [← List.drop_drop, committee, List.drop_left' (by simp), host_at _ 9 p (List.mem_range.1 m)]]
  refine (List.nodup_range).map_on fun a u b w e => ?_
  have := congrArg (fun l : Bytes => (l.headD 0).val) e
  have u := List.mem_range.1 u; have w := List.mem_range.1 w
  have h (x : Fin 256) : (List.replicate 1568 x).headD 0 = x := by rw [show 1568 = 1567 + 1 from rfl, List.replicate_succ]; rfl
  simp only [h, Fin.val_ofNat] at this
  omega
theorem filed : Filed kit.K.key act (committee, report) (tables.hashed "cohort" [committee]) :=
  ⟨laid, ⟨0, by show _ ∈ nine.members 0; rw [nine_univ]; exact mem_univ _⟩, fun _ _ => trivial, rfl, List.length_replicate .., [], .inl rfl, rfl⟩
theorem files_read : act.request.bind (decodeParts ·.2) = some [committee, report] := by
  have r : committee.length = 14211 := by rw [laid.2.1, card_zero]
  have : report.length ≤ 6 * 4425 := report_length (r := ⟨_, _, _, _, _⟩) ⟨List.length_ofFn, List.length_replicate .., .inl rfl⟩
  have big {n : ℕ} (u : n < 2 ^ 20) : n < 2 ^ 2037 := u.trans_le (@Nat.pow_le_pow_right 2 (by decide) 20 2037 (by decide))
  refine Byte.decode_encode _ ((Byte.encode_length_le _ fun p m => big ?_).trans_lt (big ?_))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> omega
  · rewrite [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil]; omega
theorem clear {l} (h : Tame tables key committee l) : ¬ (∃ z ∈ l, Bad tables z) ∧ ¬ Clash tables l := Tame.clear_any h
theorem goes_start {m : Type → Type _} (lift : {α : Type} → m α → Host nine α) (C rest n E)
    (h : Goes tables act [.inr (.hash (committeeAt committee))] (lift ((C key).plan #(nine.members 0) (nine.threshold 0) 4) >>= fun p =>
      (key, ·) <$> lifetime lift (C key) (rest act (committee, report) 4) act (committee, report) n p) E) :
    Goes tables act [] (drive lift C rest kit.K.key n) E := by
  unfold drive
  refine (goes_hear _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [files_read]
  refine (goes_game (P := fun y l => y = tables.hashed "cohort" [committee] ∧ l = [.inr (.hash (committeeAt committee))]) fun _ => .ask (.ret ⟨rfl, rfl⟩)).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [if_neg (not_not.2 filed)]
  exact h
abbrev all : List (Party nine) := [0, 1, 2, 3, 4, 5, 6, 7, 8]
abbrev picked : List (Party nine) := [0, 1, 2, 3, 4, 5, 6]
theorem widen₀ : Selector.widen 0 ({ allowed := all } : Selector nine) picked = (all, 2, 7) := by decide +kernel
theorem olds₀ : (Task.batch all.toFinset key ⟨4, 1 + 1, 7⟩ : MoulinMajority.Task nine).partyList = all :=
  (List.toFinset_sort _ (by decide)).2 (by decide)
theorem sited : Sited kit (.batch all.toFinset key ⟨4, 1 + 1, 7⟩) 0 := by
  have e : (({} : Selector nine).pick key.committee textSearch).2 = some picked := congrArg Prod.snd (pick_nine textSearch)
  have tok : (Task.batch picked.toFinset key (4 : ℕ) : MoulinMajority.Task nine).Ok :=
    ⟨by show _ ⊆ nine.members 0; rw [nine_univ]; exact subset_univ _, ⟨0, by decide⟩, by decide, by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  have := (Packed.Bound.widen_task e tok).1
  rw [show ({} : Selector nine).pick key.committee textSearch = _ from pick_nine textSearch] at this
  erw [widen₀] at this
  exact ⟨kit_ok, ⟨this, rfl⟩, by rw [olds₀]; rfl⟩
def Packs (r : Driven nine) : Prop := ∃ S, r.2.2.1 = [(S, { silent := S.map nine.point })] ∧ ∀ z, let p := ({} : Selector nine).pick r.1.committee z
  ∃ W ∈ p.2, (p.1.widen r.1.committee W).1 = S ∧ 2 ≤ (p.1.widen r.1.committee W).2.1
theorem model_one : Goes tables act [] (drive ofModel (model kit.K) (fun _ _ _ _ _ _ => throw Quit.broke) kit.K.key 1)
    (Gives fun r l => Packs r ∧ Tame tables key committee l) := by
  refine goes_start _ _ _ _ _ (goes_call (runs_pure _) ?_)
  erw [map_eq_pure_bind, lifetime, LawfulMonad.bind_assoc]
  refine (goes_hear _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  unfold round
  rw [LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  have p₀ (z) : ({} : Selector nine).pick act.key.committee z = ({ allowed := all }, some picked) := pick_nine z
  have p₁ (z) : ({} : Selector nine).pick key.committee z = ({ allowed := all }, some picked) := p₀ z
  simp only [model, p₀, p₁, List.nil_append, Bool.false_eq_true, if_false, Option.map_some, and_self, not_true, Option.getD_some]
  rw [if_neg (not_not.2 ⟨textSearch, trivial⟩)]
  erw [widen₀]
  rw [LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  rw [if_neg (not_not.2 rfl), LawfulMonad.bind_assoc]
  refine (goes_packed (k := kit) (a := act) (files := (committee, report)) rfl all 0 1 7 sited olds₀ (by simp [Tame]) 0).bind ?_
  rintro _ l ⟨rfl, tm⟩
  have inj : Function.Injective nine.point := fun a b h => Fin.ext (Nat.succ_injective h)
  have fine : Told.Fine { silent := all.map nine.point } (all.map nine.point) (nine.f key.committee) (picked.map nine.point) :=
    ⟨by simp, by simp, ⟨List.Subset.refl _, (show all.Nodup by decide).map inj⟩, by simp, by simp⟩
  simp only [Bool.false_eq_true, if_false, pure_bind, Option.elim_some, LawfulMonad.bind_assoc]
  erw [widen₀, if_pos fine]
  refine goes_call (runs_pure _) ?_
  erw [lifetime]
  refine goes_pure ⟨_, rfl, ⟨all, rfl, fun z => ?_⟩, tm⟩
  show ∃ W ∈ (({} : Selector nine).pick 0 z).2, ((({} : Selector nine).pick 0 z).1.widen 0 W).1 = all ∧ 2 ≤ ((({} : Selector nine).pick 0 z).1.widen 0 W).2.1
  rw [pick_nine]
  exact ⟨picked, rfl, by rw [widen₀], by rw [widen₀]⟩
theorem code_safe : Goes tables act [] (drive ofResult (fun _ => code (X := ext) (0 : Party nine)) (resumed kit.K) kit.K.key 1)
    fun x _ => x ≠ .error .other := by
  refine goes_start _ (fun _ => code (X := ext) 0) _ _ _ ?_
  obtain ⟨P, eP, rP⟩ : ∃ P, (code (X := ext) (0 : Party nine)).plan #(nine.members 0) (nine.threshold 0) 4 = .ok P ∧ (code (X := ext) (0 : Party nine)).read 0 P = {} := by
    rw [card_zero]
    obtain ⟨a, ea, ha⟩ := Aeneas.Std.WP.spec_imp_exists (Cd.usizeOf_spec (x := 9) (by decide))
    obtain ⟨c, ec, hc⟩ := Aeneas.Std.WP.spec_imp_exists (Cd.usizeOf_spec (x := 7) (by decide))
    obtain ⟨b, eb, hb⟩ := Aeneas.Std.WP.spec_imp_exists (Cd.usizeOf_spec (x := 4) (by decide))
    obtain ⟨_, e, P, rfl, -, r, -⟩ := Aeneas.Std.WP.spec_imp_exists (Plan.plan_meets.new nine (partyAtPoint 0 0) a c b (by omega) (by omega) (by omega))
    exact ⟨(P, none), by simp only [code, ea, ec, eb, Aeneas.Std.bind_tc_ok, e], r⟩
  rw [eP, Cd.ofResult_ok, pure_bind]
  refine (Safe.map _ ?_).goes _
  erw [lifetime]
  refine (safe_game _).bind fun b => ?_
  unfold round
  refine (safe_result _).bind fun ⟨y, p'⟩ => ?_
  have p₀ (z) : ((code (X := ext) (0 : Party nine)).read act.key.committee P).pick act.key.committee z = ({ allowed := all }, some picked) := by
    rw [show act.key.committee = 0 from rfl, rP]; exact pick_nine z
  haveI : Nonempty (Search nine) := ⟨textSearch⟩
  simp only [p₀, exists_const]
  split_ifs with c₁ c₂ c₃
  · have := c₂.2.1; rw [show act.key.committee = 0 from rfl, card_zero] at this; omega
  · exact safe_broke
  swap; · exact safe_broke
  split
  swap; · exact safe_pure _
  refine (safe_result _).bind fun _ => safe_ite safe_broke ((safe_batch ..).bind fun ⟨y, s, r⟩ => ?_)
  have tail {g : Told → List (Party nine) × Told} (p) : Safe tables act (do
      let p ← y.elim (pure p) fun y => ofResult ((code (X := ext) (0 : Party nine)).note p y)
      let (p', l, r') ← lifetime ofResult (code (X := ext) 0) (resumed kit.K act (committee, report) 4) act (committee, report) 0 p
      pure (p', (y.map g).toList ++ l, r ++ r') : Host nine (Lifetime nine)) :=
    Safe.bind (by cases y; exacts [safe_pure _, safe_result _]) fun _ => Safe.bind (safe_pure _) fun _ => safe_pure _
  dsimp only
  split
  exacts [(safe_result _).bind tail, (safe_pure _).bind tail]
end Nine
end Wt
open Refine.MoulinMajorityFull.Coordinator.Wt Refine.MoulinMajorityFull.Coordinator.Wt.Nine in
theorem packsMet_of (h : CodedOnCode) : PacksMet := fun hw => by
  have valid (pk) : ext.valid pk = true ↔ Nine.kit.K.key pk := iff_of_true rfl trivial
  refine ⟨Plan.nine, Nine.kit, ext, 0, Unit, ans tables Nine.act, (), Nine.kit_ok, valid, held, ans_at _ _, ?_, fun e u => ?_⟩
  · have t := Holds.tracks (R := fun x => ∃ r, x.1 = .ok r ∧ Nine.Packs r) (fun _ _ u ⟨z, m, b⟩ => ⟨z, u m, b⟩)
      (by rintro ⟨_, s⟩ l ⟨r, rfl, g, tm⟩; exact ⟨⟨r, rfl, g⟩, nofun, (clear tm).1⟩) (h Plan.nine Nine.kit ext 0 Nine.kit_ok hw valid held 1)
      (Nine.model_one _) []
    exact ((t.and (Nine.code_safe _)).mono fun y _ u => u.1.resolve_right u.2).dist
  · obtain ⟨_, -, -, tm⟩ := (Nine.model_one _).logged e u
    exact clear tm
end Coordinator
end Refine.MoulinMajorityFull
