import Refine.MoulinMajorityFull.Proof.CoordinatorWitnessRun
import Refine.MoulinMajorityFull.Proof.KeyShareMath
import Refine.MoulinMajorityFull.Witness.BitesRun
import MoulinMajority.Proof.Selection.Text
import MoulinMajority.Witness.Controls.JudgeJoin
import MoulinMajority.Witness.Controls.JudgeSearch
open MoulinMajority MoulinMajority.Ablation
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator.Wt
open Classical Finset Shared.Games Moulin.Proof Common Refine.MoulinMajorityFull.Witness
open Moulin.Engine (nth)

def tables : Tables where
  fn f := match f with | .hash y => Rust.fix 64 y | .g .. => fun _ => 0 | .prf .. => fun _ => 0
  ora z := by cases z <;> exact 0
  K := kem
  valid _ := true
  hx _ _ := 0
  ux _ := ⟨0, by decide +kernel⟩
  x128 _ _ := 0
  more _ _ := 0
  align := 0
def seeds (j : Party three) : Dig := fun _ => if j = j1 then 0 else 1
def committee : Bytes := [three.threshold 0, #(three.members 0), Up.most (three.params 0) + 65].map (.ofNat 256) ++ (committeeOf fun j => (kit.K.gen (seeds j)).1).drop 3
def key : KeyInfo := ⟨0, 0, 0, 0, 0⟩
def report : Bytes := Approvals.Report.write ⟨tables.hashed "cohort" [committee], List.replicate 64 0, key.rho, key.t, []⟩
def act (sd : Party three → Bytes) (mu : Finset (Party three)) : ByteBlame.CorruptReply three := ⟨sd, mu, key, tables.hashed "cohort" [committee], List.replicate 64 0, 4,
  some ([], encode [committee, report]), false, textSearch⟩
variable {sd : Party three → Bytes} {mu : Finset (Party three)}
theorem laid : Laid three 0 committee := by
  have := fits_committee tables seeds fun e => by simpa [seeds, j1, j2] using congrFun e 0
  have d (n) : committee.drop (3 + n) = (committeeOf fun j => (kit.K.gen (seeds j)).1).drop (3 + n) := by
    rw [← List.drop_drop, ← List.drop_drop, committee, List.drop_left' (by simp)]
  refine ⟨List.take_left' rfl, ?_, by simp only [d]; exact this.2.2.1⟩
  rw [committee, List.length_append, List.length_drop, this.2.1]; simp; omega
theorem on_zero : three.members 0 = univ := by rw [three_on, if_pos rfl]
theorem card_zero : #(three.members 0) = 3 := by rw [on_zero, card_univ, Fintype.card_fin]; rfl
theorem filed : Filed kit.K.key (act sd mu) (committee, report) (tables.hashed "cohort" [committee]) :=
  ⟨laid, ⟨j1, by show j1 ∈ three.members 0; rw [on_zero]; exact mem_univ _⟩, fun _ _ => trivial, rfl, List.length_replicate .., [], .inl rfl, rfl⟩
theorem files_read : (act sd mu).request.bind (decodeParts ·.2) = some [committee, report] := by
  have r : committee.length = 4803 := by rw [laid.2.1, card_zero]
  have : report.length ≤ 6 * 4425 := report_length (r := ⟨_, _, _, _, _⟩) ⟨List.length_ofFn, List.length_replicate .., .inl rfl⟩
  have big {n : ℕ} (u : n < 2 ^ 20) : n < 2 ^ 2037 := u.trans_le (@Nat.pow_le_pow_right 2 (by decide) 20 2037 (by decide))
  refine Byte.decode_encode _ ((Byte.encode_length_le _ fun p m => big ?_).trans_lt (big ?_))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at m; rcases m with rfl | rfl <;> omega
  · have key (a b : Bytes) : ([a, b].map fun p => 256 + p.length).sum = 256 + a.length + (256 + b.length) := by simp
    rw [key]; omega
theorem second (w : String) (l : List Bytes) (h : 8 * (label w).length < 256) (h0 : (label w).length ≠ 0) :
    (tables.call (.hash (encode (label w :: l))) 1).val = 8 * (label w).length := by
  have : (8 * (label w).length).log2 / 8 + 1 = 1 := by
    have := (Nat.log2_lt (n := 8 * (label w).length) (k := 8) (by omega)).2 h; omega
  show ((encode (label w :: l)).getD 1 0).val = _
  simp [encode_form, this, le, Nat.mod_eq_of_lt h]
theorem Tame.clear_any {roster : Bytes} {l} (h : Tame tables key roster l) : ¬ (∃ z ∈ l, Bad tables z) ∧ ¬ Clash tables l := by
  have a : (tables.call (.hash (committeeAt roster)) 1).val = _ := second "cohort" [roster] (by decide) (by decide)
  have b : (tables.call (.hash (imageAt tables key)) 1).val = _ := second "image" [MoulinMajority.pack [(true, 1536)] (ofQ (nth ((tables.ora (.a key.rho)).app fun n => (ofQ (nth key.t) n).2)))] (by decide) (by decide)
  have c : (tables.call (.hash (keyIn tables key)) 1).val = _ := second "key" [List.ofFn key.rho, MoulinMajority.pack [(true, 1536)] (ofQ (nth key.t)), List.ofFn (tables.call (.hash (imageAt tables key)))] (by decide) (by decide)
  rw [show (label "cohort").length = 17 by decide] at a
  rw [show (label "image").length = 16 by decide] at b
  rw [show (label "key").length = 14 by decide] at c
  refine ⟨fun ⟨z, m, u⟩ => ?_, ?_⟩
  · have := h m
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl <;> exact u
  · rintro ⟨y, y', n, ⟨m, m', e⟩ | ⟨m, -⟩ | ⟨m, -⟩⟩
    · have u := h m; have u' := h m'
      have e := congrArg (fun d : Dig => (d 1).val) e
      simp only [List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or, Sum.inr.injEq, Fun.hash.injEq] at u u'
      rcases u with rfl | rfl | rfl <;> rcases u' with rfl | rfl | rfl <;> first | exact n rfl | omega
    all_goals simpa using h m
theorem Tame.clear {l} (h : Tame tables key committee l) : ¬ (∃ z ∈ l, Bad tables z) ∧ ¬ Clash tables l := h.clear_any
def set₀ : List (Party three) := ((three.members 0).sort (· ≤ ·)).take (three.threshold 0)
theorem pick₀ (z : Search three) : ({} : Selector three).pick 0 z = ({ allowed := (three.members 0).sort (· ≤ ·) }, some set₀) :=
  Judge.pick_start Judge.pickPlain z 0 (by rw [card_zero]; exact le_rfl)
theorem widen₀ (p : Selector three) (W) : p.widen 0 W = (W, 0, 0) := by
  unfold Selector.widen; exact if_pos (.inl (by decide))
theorem set_eq : set₀ = (univ : Finset (Party three)).sort (· ≤ ·) := by
  rw [set₀, on_zero, List.take_of_length_le (by rw [length_sort, ← on_zero, card_zero]; exact le_rfl)]
theorem set_cons : ∃ i L, set₀ = i :: L := by
  cases e : set₀ with
  | nil => have := congrArg List.length (set_eq.symm.trans e); rw [length_sort, ← on_zero, card_zero] at this; cases this
  | cons i L => exact ⟨i, L, rfl⟩
theorem olds₀ : (Task.batch set₀.toFinset key 4 : MoulinMajority.Task three).partyList = set₀ := by
  show set₀.toFinset.sort (· ≤ ·) = _
  rw [set_eq, sort_toFinset]
theorem indexed {i L} (e : set₀ = i :: L) : Indexed kit (.batch set₀.toFinset (act sd mu).key 4) i := by
  refine ⟨kit_ok, ⟨⟨?_, ⟨i, by simp [Task.parties, e]⟩, ?_, by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩, rfl⟩, by rw [show (act sd mu).key = key from rfl, olds₀, e]; rfl, rfl⟩
  · show _ ⊆ three.members 0; rw [on_zero]; exact subset_univ _
  · show 3 ≤ #set₀.toFinset; rw [set_eq, sort_toFinset, card_univ, Fintype.card_fin]; exact le_rfl
theorem goes_start {m : Type → Type _} (lift : {α : Type} → m α → Host three α) (C rest n E)
    (h : Goes tables (act sd mu) [.inr (.hash (committeeAt committee))] (lift ((C key).plan #(three.members 0) (three.threshold 0) 4) >>= fun p =>
      (key, ·) <$> lifetime lift (C key) (rest (act sd mu) (committee, report) 4) (act sd mu) (committee, report) n p) E) :
    Goes tables (act sd mu) [] (drive lift C rest kit.K.key n) E := by
  unfold drive
  refine (goes_hear _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [files_read]
  refine (goes_game (P := fun y l => y = tables.hashed "cohort" [committee] ∧ l = [.inr (.hash (committeeAt committee))]) fun _ => .ask (.ret ⟨rfl, rfl⟩)).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [if_neg (not_not.2 filed)]
  exact h
theorem tame₀ : Tame tables key committee [.inr (.hash (committeeAt committee))] := by simp [Tame]
def Silent (r : Driven three) : Prop := ∃ S, S ≠ [] ∧ r.2.2.1 = [(S, { silent := S.map three.point })] ∧ r.2.1.queue = S
theorem model_zero : Goes tables (act sd mu) [] (drive ofModel (model kit.K) (fun _ _ _ _ _ _ => throw Quit.broke) kit.K.key 0)
    (Gives fun r l => r.2 = ({}, [], []) ∧ Tame tables key committee l) :=
  goes_start _ _ _ _ _ (goes_call (runs_pure _) fun _ => .ret ⟨_, rfl, rfl, tame₀⟩)
theorem model_one : Goes tables (act sd univ) [] (drive ofModel (model kit.K) (fun _ _ _ _ _ _ => throw Quit.broke) kit.K.key 1)
    (Gives fun r l => Silent r ∧ Tame tables key committee l) := by
  obtain ⟨i, L, e⟩ := set_cons
  refine goes_start _ _ _ _ _ (goes_call (runs_pure _) ?_)
  erw [map_eq_pure_bind, lifetime, LawfulMonad.bind_assoc]
  refine (goes_hear _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  unfold round
  rw [LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  have p₀ (z) : ({} : Selector three).pick (act sd univ).key.committee z = ({ allowed := (three.members 0).sort (· ≤ ·) }, some (i :: L)) := e ▸ pick₀ z
  have p₁ (z) : ({} : Selector three).pick key.committee z = ({ allowed := (three.members 0).sort (· ≤ ·) }, some (i :: L)) := p₀ z
  simp only [model, p₀, p₁, List.nil_append, Bool.false_eq_true, if_false, Option.map_some, and_self, not_true, Option.getD_some]
  rw [if_neg (not_not.2 ⟨textSearch, trivial⟩)]
  erw [widen₀]
  rw [LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  rw [if_neg (not_not.2 rfl), LawfulMonad.bind_assoc]
  refine (goes_batch (k := kit) (files := (committee, report)) rfl (i :: L) i (e ▸ indexed e) (e ▸ olds₀) tame₀ 0).bind ?_
  rintro _ l ⟨rfl, tm⟩
  have nd : (i :: L).Nodup := e ▸ set_eq ▸ sort_nodup _ _
  have inj : Function.Injective three.point := fun a b h => Fin.ext (Nat.succ_injective h)
  have fine : Told.Fine { silent := (i :: L).map three.point } ((i :: L).map three.point) (three.f key.committee) :=
    ⟨by simp, by simp, ⟨List.Subset.refl _, nd.map inj⟩, by simp, by simp⟩
  simp only [Bool.false_eq_true, if_false, pure_bind, Option.elim_some, LawfulMonad.bind_assoc]
  erw [widen₀, if_pos fine]
  refine goes_call (runs_pure _) ?_
  erw [lifetime]
  refine goes_pure ⟨_, rfl, ⟨i :: L, by simp, rfl, ?_⟩, tm⟩
  show (Selector.note _ _ _ _).queue = _
  simp only [Selector.note, Told.found, Option.map_none, Option.elim_none, List.filter_nil, List.nil_append, List.filterMap_map]
  refine (List.filterMap_congr fun j m => ?_).trans List.filterMap_some
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨j, m, decide_eq_true rfl⟩ : ((i :: L).find? (three.point · = three.point j)).isSome)
  exact hb.trans (congrArg some (inj (by simpa using List.find?_some hb)))
def j0 : Party three := ⟨0, by decide⟩
def Named (r : Driven three) : Prop := ∃ S, ∃ c ∈ S, c ∈ three.corrupt ∧ r.2.1.blamed = [c] ∧
  r.2.2.1 = [(S, { blamed := [three.point c], silent := (S.filter (· ≠ c)).map three.point })]
theorem model_name : Goes tables (act (fun _ => [0]) (univ.erase j0)) [] (drive ofModel (model kit.K) (fun _ _ _ _ _ _ => throw Quit.broke) kit.K.key 1)
    (Gives fun r l => Named r ∧ Tame tables key committee l) := by
  obtain ⟨i, L, e⟩ := set_cons
  have all (j : Party three) : j ∈ i :: L := by rw [← e, set_eq]; simp
  refine goes_start _ _ _ _ _ (goes_call (runs_pure _) ?_)
  erw [map_eq_pure_bind, lifetime, LawfulMonad.bind_assoc]
  refine (goes_hear _).bind ?_
  rintro _ _ ⟨rfl, rfl⟩
  unfold round
  rw [LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  have p₀ (z) : ({} : Selector three).pick (act (fun _ => [0]) (univ.erase j0)).key.committee z = ({ allowed := (three.members 0).sort (· ≤ ·) }, some (i :: L)) := e ▸ pick₀ z
  have p₁ (z) : ({} : Selector three).pick key.committee z = ({ allowed := (three.members 0).sort (· ≤ ·) }, some (i :: L)) := p₀ z
  simp only [model, p₀, p₁, List.nil_append, Bool.false_eq_true, if_false, Option.map_some, and_self, not_true, Option.getD_some]
  rw [if_neg (not_not.2 ⟨textSearch, trivial⟩)]
  erw [widen₀]
  rw [LawfulMonad.bind_assoc]
  refine goes_call (runs_pure _) ?_
  rw [if_neg (not_not.2 rfl), LawfulMonad.bind_assoc]
  refine (goes_named (k := kit) (files := (committee, report)) (mem_singleton_self j0) rfl rfl (i :: L) (all j0) i (e ▸ indexed e) (e ▸ olds₀)
    (List.ne_nil_of_mem (a := j1) (List.mem_filter.2 ⟨all j1, by decide⟩)) tame₀ 0).bind ?_
  rintro _ l ⟨rfl, tm⟩
  have nd : (i :: L).Nodup := e ▸ set_eq ▸ sort_nodup _ _
  have inj : Function.Injective three.point := fun a b h => Fin.ext (Nat.succ_injective h)
  have fine : Told.Fine { blamed := [three.point j0], silent := ((i :: L).filter (· ≠ j0)).map three.point } ((i :: L).map three.point) (three.f key.committee) :=
    ⟨List.cons_subset.2 ⟨List.mem_map_of_mem (all j0), List.nil_subset _⟩, by simp,
      ⟨List.map_subset _ List.filter_sublist.subset, (nd.filter _).map inj⟩, by simp, by simp⟩
  simp only [Bool.false_eq_true, if_false, pure_bind, Option.elim_some, LawfulMonad.bind_assoc]
  erw [widen₀, if_pos fine]
  refine goes_call (runs_pure _) ?_
  erw [lifetime]
  refine goes_pure ⟨_, rfl, ⟨i :: L, j0, all j0, mem_singleton_self j0, ?_, rfl⟩, tm⟩
  show (Selector.note _ _ _ _).blamed = _
  simp only [Selector.note, Told.found, Option.map_none, Option.elim_none, List.nil_append, List.map_nil, List.foldl_nil, List.countP_nil]
  rw [show _ \ _ = ({j0} : Finset (Party three)) by ext j; simp [inj.eq_iff]; exact fun e => e ▸ by simpa using all j0, sort_singleton]
end Refine.MoulinMajorityFull.Coordinator.Wt
