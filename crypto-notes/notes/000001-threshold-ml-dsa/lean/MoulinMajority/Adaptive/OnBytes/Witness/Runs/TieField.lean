import MoulinMajority.Adaptive.OnBytes.Witness.Runs.Tie
/-! # Fields and parsed replies of plain runs, on both wires -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Witness.Runs
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {Q : Keep G}

section
variable (t : MoulinMajority.Task (S0 G)) (f : MoulinMajority.Field (S0 G)) (i j : Party G)
theorem up_slots : (upT t).slots = t.slots := by cases t <;> rfl
theorem up_attempts : (upT t).attempts = t.attempts := by cases t <;> rfl
theorem up_parties : (upT t).parties = t.parties := by cases t <;> rfl
theorem up_receivers : (upT t).receivers = t.receivers := by cases t <;> rfl
theorem up_f : (upT t).f = t.f := by cases t <;> rfl
theorem up_audits : (upT t).audits = t.audits := by cases t <;> rfl
theorem up_candidates : (upT t).candidates = t.candidates := by cases t <;> rfl
theorem up_rounders : (upT t).rounders = t.rounders := by cases t <;> rfl
theorem up_keygen : ((upT t) matches .keygen _) = (t matches .keygen _) := by cases t <;> rfl
theorem up_partyList : (upT t).partyList = t.partyList := by cases t <;> rfl
theorem up_receiverList : (upT t).receiverList = t.receiverList := by cases t <;> rfl
theorem up_lists : (upT t).partyList ++ (upT t).receiverList = t.partyList ++ t.receiverList := by cases t <;> rfl
theorem up_number : (upT t).number i = t.number i := by cases t <;> rfl
theorem up_part : (upT t).part i = t.part i := by cases t <;> rfl
theorem up_dealers : (upT t).dealers = t.dealers := by cases t <;> rfl
theorem up_partners : (upT t).partners i = t.partners i := by cases t <;> rfl
theorem up_groups (n) : (upT t).groups n = t.groups n := by cases t <;> rfl
theorem up_senders : (upField f).senders (upT t) = f.senders t := by cases t <;> cases f <;> rfl
theorem up_online (n live taken) : onlineRounds (upT t) n live taken = (MoulinMajority.onlineRounds t n live taken).map (List.map upField) := by cases t <;> rfl
theorem up_inj_deal (d) : upField f = .deal d ↔ f = .deal d := by cases f <;> simp [upField]
variable {t} (ht : t.slots = 0)
include ht
theorem plain_cases : (∃ ρ, t = .keygen ρ) ∨ (∃ S k K w, t = .batch S k ⟨K, 0, w⟩) ∨ ∃ S k ρ, t = .reshare S k ρ := by
  rcases t with ρ | ⟨S, k, K, _ | n, w⟩ | ⟨S, k, ρ⟩
  exacts [.inl ⟨_, rfl⟩, .inr (.inl ⟨_, _, _, _, rfl⟩), (nomatch ht), .inr (.inr ⟨_, _, _, rfl⟩)]
theorem up_dealForm (d) : dealForm (upT t) d = MoulinMajority.dealForm t d := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases d <;> rfl
theorem up_targets : (upField f).targets (upT t) i = f.targets t i := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases f <;> first | rfl | (rename_i d; cases d <;> rfl)
theorem up_entry' : (upField f).entry (upT t) i = f.entry t i := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases f <;> rfl
theorem up_piece : (upField f).piece (upT t) = f.piece t := by
  cases f with
  | deal d => exact congrArg (·, 0) (up_dealForm ht d)
  | batched n x => exact congrArg (fun g => ([(x.1, g)], 32)) (up_groups t x.2)
  | _ => rfl
theorem up_sources : (upField f).sources (upT t) i = f.sources t i := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases f <;> first | rfl | (rename_i d; cases d <;> rfl)
theorem up_common : (upField f).common (upT t) = f.common t := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> cases f <;> rfl
theorem up_rounds : (upT t).rounds = t.rounds.map (List.map upField) := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rfl
end
/-- The fields of plain runs and of signing sessions. -/
def Plainish : MoulinMajority.Field (S0 G) → Prop | .packed _ => False | _ => True
theorem up_pieceAt {t : MoulinMajority.Task (S0 G)} (ht : t.slots = 0) (f : MoulinMajority.Field (S0 G)) (i : Party G) (k : Plainish f) :
    (upField f).pieceAt (upT t) i = f.pieceAt t i := by
  cases f with
  | packed _ => exact k.elim
  | deal d => exact up_piece (.deal d) ht
  | batched n x => exact up_piece (.batched n x) ht
  | _ => rfl
theorem rounds_plainish {t : MoulinMajority.Task (S0 G)} (ht : t.slots = 0) : ∀ r ∈ t.rounds, ∀ f ∈ r, Plainish f := by
  rcases plain_cases ht with ⟨_, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> simp [MoulinMajority.Task.rounds, MoulinMajority.checkRounds, Plainish]
theorem online_plainish (t : MoulinMajority.Task (S0 G)) (n a b) : ∀ r ∈ MoulinMajority.onlineRounds t n a b, ∀ f ∈ r, Plainish f := by
  simp [MoulinMajority.onlineRounds, Plainish]
theorem mem_getD' {A : Type} {L : List (List A)} {n : ℕ} {a : A} (m : a ∈ L.getD n []) : ∃ r ∈ L, a ∈ r := by
  rw [List.getD_eq_getElem?_getD] at m
  cases q : L[n]? with
  | none => rw [q] at m; cases m
  | some r => rw [q] at m; exact ⟨r, List.mem_of_getElem? q, m⟩

/-- A parsed reply of the static wire. -/
def upCut (x : MoulinMajority.Cut (S0 G)) : Cut G := ⟨x.cs.map fun y => ((upField y.1.1, y.1.2), y.2), x.ps.map fun y => ((upField y.1.1, y.1.2), y.2)⟩
variable {l : MoulinMajority.Link (S0 G)} {l' : Link G} {rid : Option (SessionId G)} {wide : Option ℕ} (x : MoulinMajority.Cut (S0 G)) (j : Party G)
theorem up_fields (ht : l.task.slots = 0) : (upLink l rid wide).fields = l.fields.map upField ∧ ∀ f ∈ l.fields, Plainish f := by
  unfold Link.fields MoulinMajority.Link.fields
  show (if l.attempts = 0 then (upT l.task).rounds.getD l.n [] else (onlineRounds (upT l.task) l.attempts l.live l.taken).getD (l.n - l.start) []) = _ ∧ _
  by_cases a : l.attempts = 0
  · rw [if_pos a, if_pos a, up_rounds ht]
    exact ⟨List.getD_map (l := l.task.rounds) (d := []) (List.map upField), fun f m => let ⟨r, u, v⟩ := mem_getD' m; rounds_plainish ht r u f v⟩
  · rw [if_neg a, if_neg a, up_online]
    exact ⟨List.getD_map (l := MoulinMajority.onlineRounds ..) (d := []) (List.map upField), fun f m => let ⟨r, u, v⟩ := mem_getD' m; online_plainish _ _ _ _ r u f v⟩
theorem LinkRel.fields (e : LinkRel Q l l') : l'.fields = l.fields.map upField ∧ ∀ f ∈ l.fields, Plainish f := by
  rw [e.1]; exact up_fields e.2.1
theorem LinkRel.task (e : LinkRel Q l l') : l'.task = upT l.task := by rw [e.1]; rfl
theorem LinkRel.party (e : LinkRel Q l l') : l'.party = l.party := by rw [e.1]; rfl
def csOf (t : MoulinMajority.Task (S0 G)) (F : List (MoulinMajority.Field (S0 G))) : List (MoulinMajority.Field (S0 G) × Option (Party G) × Form × ℕ) :=
  F.flatMap fun f => ((f.senders t).map some ++ [none]).zip (f.common t) |>.map (f, ·)
def psOf (t : MoulinMajority.Task (S0 G)) (F : List (MoulinMajority.Field (S0 G))) (i : Party G) : List (MoulinMajority.Field (S0 G) × Party G) :=
  F.flatMap fun f => (f.sources t i).map (f, ·)
theorem cutS (l : MoulinMajority.Link (S0 G)) (a b : Bytes) : l.cut a b = (cutBy ((csOf l.task l.fields).map (·.2.2)) a).bind fun p =>
    (cutBy ((psOf l.task l.fields l.party).map fun x => x.1.pieceAt l.task x.2) b).map fun q =>
      ⟨((csOf l.task l.fields).map fun x => (x.1, x.2.1)).zip p, (psOf l.task l.fields l.party).zip q⟩ := by
  unfold MoulinMajority.Link.cut csOf psOf
  dsimp only
  cases cutBy _ a with
  | none => rfl
  | some p => cases cutBy _ b <;> rfl
theorem zip_up {A A' B : Type} (u : A → A') (l : List A) (p : List B) : (l.map u).zip p = (l.zip p).map fun y => (u y.1, y.2) := List.zip_map_left
theorem LinkRel.cut (e : LinkRel Q l l') (a b : Bytes) : l'.cut a b = (l.cut a b).map upCut := by
  have ht := e.2.1
  have hcs : (l'.fields.flatMap fun f => ((f.senders (upT l.task)).map some ++ [none]).zip (f.common (upT l.task)) |>.map (f, ·)) =
      (csOf l.task l.fields).map fun x => (upField x.1, x.2) := by
    rw [e.fields.1, List.flatMap_map, csOf, List.map_flatMap]
    congr 1; funext f
    rw [List.map_map, up_senders, up_common _ ht]; rfl
  have hps : (l'.fields.flatMap fun f => (f.sources (upT l.task) l.party).map (f, ·)) = (psOf l.task l.fields l.party).map fun x => (upField x.1, x.2) := by
    rw [e.fields.1, List.flatMap_map, psOf, List.map_flatMap]
    congr 1; funext f
    rw [List.map_map, up_sources _ _ ht]; rfl
  have pl : ∀ x ∈ psOf l.task l.fields l.party, Plainish x.1 := fun x m => by
    obtain ⟨f, mf, mz⟩ := List.mem_flatMap.1 m
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 mz
    exact e.fields.2 f mf
  rw [cutS]
  unfold Link.cut
  rw [e.task, e.party]
  dsimp only
  erw [hcs, hps]
  generalize csOf l.task l.fields = cs
  generalize psOf l.task l.fields l.party = ps at pl
  have e1 : (cs.map fun x => (upField x.1, x.2)).map (·.2.2) = cs.map (·.2.2) := List.map_map
  have e2 : (ps.map fun x => (upField x.1, x.2)).map (fun x => x.1.pieceAt (upT l.task) x.2) = ps.map fun x => x.1.pieceAt l.task x.2 :=
    List.map_map.trans (List.map_congr_left fun x m => up_pieceAt ht _ _ (pl x m))
  erw [e1, e2]
  cases cutBy _ a with
  | none => rfl
  | some p =>
    cases cutBy _ b with
    | none => rfl
    | some q =>
      refine congrArg some (congrArg₂ Cut.mk ?_ ?_)
      · have e3 : (cs.map fun x => (upField x.1, x.2)).map (fun x => (x.1, x.2.1)) =
            (cs.map fun x => (x.1, x.2.1)).map fun y : MoulinMajority.Field (S0 G) × Option (Party G) => (upField y.1, y.2) := by simp only [List.map_map]; rfl
        exact (congrArg (·.zip p) e3).trans (zip_up ..)
      · exact zip_up ..
theorem LinkRel.cut_plainish (e : LinkRel Q l l') {a b : Bytes} (c : l.cut a b = some x) : ∀ y ∈ x.cs, Plainish y.1.1 := by
  rw [cutS] at c
  obtain ⟨p, -, c⟩ := Option.bind_eq_some_iff.1 c
  obtain ⟨q, -, rfl⟩ := Option.map_eq_some_iff.1 c
  intro y m
  obtain ⟨z, mz, ez⟩ := List.mem_map.1 (List.of_mem_zip m).1
  obtain ⟨f, mf, mz⟩ := List.mem_flatMap.1 mz
  obtain ⟨_, -, rfl⟩ := List.mem_map.1 mz
  exact (congrArg Prod.fst ez : f = _) ▸ e.fields.2 f mf
theorem up_listed : (upCut x).listed j = (x.listed j).map fun y => (upField y.1, y.2) := by
  simp only [Cut.listed, MoulinMajority.Cut.listed, upCut, List.find?_map, Option.map_map, comp_def]
  congr 2
  funext y
  obtain ⟨⟨f, p⟩, z⟩ := y
  cases f <;> rfl
theorem up_bytes : (upCut x).bytes j = x.bytes j := by
  simp only [Cut.bytes, MoulinMajority.Cut.bytes, up_listed]; cases x.listed j <;> rfl
theorem up_find {β : Type} (p : MoulinMajority.Field (S0 G) → Option β) (p' : Field G → Option β) (e : ∀ f, p' (upField f) = p f) : (upCut x).find p' = x.find p := by
  simp only [Cut.find, MoulinMajority.Cut.find, upCut, List.findSome?_map, comp_def, e]
theorem up_word : (upCut x).word = x.word := by
  unfold Cut.word MoulinMajority.Cut.word
  rw [up_find x _ _ fun f => ?_]
  cases f <;> rfl
end MoulinMajority.Adaptive.OnBytes.Witness.Runs
