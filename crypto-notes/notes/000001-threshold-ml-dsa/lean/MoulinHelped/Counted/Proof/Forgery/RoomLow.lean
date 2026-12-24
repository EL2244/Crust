import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Counted.Proof.Forgery.RoomBase
import MoulinHelped.Proof.Packed.Base
open MoulinHelped.Counted.Programs
noncomputable section
namespace MoulinHelped.Counted.Forgery.Room
open Classical Shared.Games Moulin.Proof MoulinHelped Common MoulinHelped.Counted.Programs
open MoulinHelped.Counted.Programs.Mask (leaves_bind leaves_any leaves_via)
variable {G : Setup} {α : Type}

def reads : Use → Bool → ℕ | .online, _ => 0 | .opening _, true => 0 | _, _ => 1
def fixed : Disclosure → ℕ | .draws x _ => reads x.1 x.2.1 | .dither .. => 8
def gain : StepCall G ⊕ SecretCall G → ℕ
  | .inr (.draws _ x) => reads x.1 x.2.1 | .inr (.dither ..) => 8 | .inr (.disclose _ l) => (l.map fixed).sum | _ => 0
theorem reads_input {x : StreamId} {y} (e : x.input = some y) : reads x.1 x.2.1 = 1 := by
  rcases x with ⟨_ | _ | _ | _ | _, _ | _, i, j⟩ <;> first | rfl | cases e
theorem sum_uses : (uses.map fun u => reads u false + reads u true).sum = 42 := by
  rw [uses, Finset.sum_map_toList]; decide +kernel

theorem count_holdAll (t : Programs.Shelf G) (c y v) : (t.holdAll c y v).count = t.count + 8 := by
  have (L : List (Fin 8)) (t : Programs.Shelf G) : (L.foldl (fun s (j : Fin 8) => s.hold (Shelf.dither c y j) (v j)) t).count = t.count + L.length := by
    induction L generalizing t with
    | nil => rfl
    | cons j L ih => rw [List.foldl_cons, ih]; simp only [Shelf.hold, List.length_cons]; omega
  exact (this ..).trans (by rw [List.length_finRange])
theorem fix_grows (t : Programs.Shelf G) (c : ℕ) (f : Disclosure) : Leaves (fun s => s.count ≤ t.count + fixed f) (t.fix c f) := by
  cases f with
  | draws x v =>
    simp only [Shelf.fix, fixed]
    cases e : x.input with
    | none => exact Nat.le_add_right ..
    | some y =>
      rw [reads_input e, Option.elim_some]; split_ifs
      exacts [leaves_all fun _ => le_rfl, Nat.le_add_right ..]
  | dither y r d =>
    simp only [Shelf.fix, fixed]; split_ifs
    exacts [leaves_all fun _ => (count_holdAll ..).le, Nat.le_add_right ..]
theorem fold_grows (c : ℕ) (l : List Disclosure) (t : Programs.Shelf G) :
    Leaves (fun s => s.count ≤ t.count + (l.map fixed).sum) (l.foldlM (fun s => s.fix c) t) := by
  induction l generalizing t with
  | nil => exact le_rfl
  | cons f l ih =>
    rw [List.foldlM_cons]
    exact leaves_bind (fix_grows t c f) fun s h => leaves_mono (ih s) fun _ g => by simp only [List.map_cons, List.sum_cons]; omega
theorem answer_grows (k : Kit G) (t : Programs.Shelf G) (x : SecretCall G) : Leaves (fun r => r.2.count ≤ t.count + gain (.inr x)) (t.answer k x) := by
  cases x <;> simp only [Shelf.answer, gain, Shelf.drawn, Nat.add_zero]
  case draws n x =>
    cases x.input; · exact Nat.le_add_right ..
    cases (t.names n).getD (.inr []); swap; · exact leaves_all fun _ => Nat.le_add_right ..
    simp only [Option.elim_some, Sum.elim_inl]
    cases t.told _; swap; · exact Nat.le_add_right ..
    rw [Option.elim_none]; split_ifs
    exacts [fun v => leaves_map (fix_grows t _ (.draws x v)), leaves_all fun _ => Nat.le_add_right ..]
  case dither n y r =>
    split_ifs
    exacts [leaves_all fun _ => (count_holdAll ..).le, leaves_all fun _ => Nat.le_add_right ..]
  case disclose n l =>
    cases (t.names n).getD (.inr []); swap; · exact Nat.le_add_right ..
    exact leaves_bind (leaves_any _) fun x _ => leaves_map (fold_grows _ l (t.show _ x))
  case enc h => cases h <;> dsimp only <;> (try split_ifs) <;> first | exact leaves_all fun _ => le_rfl | exact le_rfl
  case refused n x =>
    rcases x with x | ⟨y, h⟩ <;> dsimp only
    · cases x.input; exacts [le_rfl, leaves_all fun _ => le_rfl]
    · exact leaves_all fun _ => le_rfl
  case pair h ct n x y =>
    cases (t.kems n).getD (.inr [])
    · change Shelf.count (ite ..) ≤ _; split_ifs <;> exact le_rfl
    · exact leaves_bind (leaves_any _) fun _ _ => leaves_bind (leaves_any _) fun _ _ => le_rfl
  case run n y => cases (t.pairs n).getD (.inr []); exacts [le_rfl, leaves_all fun _ => le_rfl]
  case onlinePad n y h =>
    cases (t.pairs n).getD (.inr []); swap; · exact leaves_all fun _ => le_rfl
    rw [Sum.elim_inl]
    cases t.told _; exacts [leaves_all fun _ => le_rfl, le_rfl]
  case check n y τ => split_ifs; exacts [leaves_all fun _ => le_rfl, le_rfl]
  all_goals first | exact leaves_all fun _ => le_rfl | exact le_rfl
theorem relay_grows (k : Kit G) (x) (t : Programs.Shelf G) : Leaves (fun r => r.2.count ≤ t.count + gain x) ((relay' k α).host x t) := by
  rcases x with (_ | _ | _ | _ | _) | x
  exacts [fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, leaves_via (answer_grows k t x) _]

theorem pays_safely (x : SecretCall G) : Pays gain (safely x) (gain (.inr x)) Any := ⟨le_rfl, fun _ => trivial⟩
theorem pays_bare (x : StepCall G) : Pays gain (bare x) 0 Any := ⟨le_rfl, fun _ => trivial⟩
theorem sum_le {ι : Type} {c : ι → ℕ} {n : ℕ} (h : ∀ i, c i ≤ n) (L : List ι) : (L.map c).sum ≤ L.length * n := by
  simpa using List.sum_le_card_nsmul (L.map c) n (by simpa using fun i _ => h i)
theorem pays_arc (l : Link G) (o i j : Party G) : Pays gain (l.streamsFor o i j) 42 Any := by
  unfold Link.streamsFor
  refine (pays_mapM (c := fun u => reads u false + reads u true) (fun u => Pays.two _ ?_ ?_) _).bind (m := 0) (fun _ _ => trivial) (by rw [sum_uses])
  all_goals
    dsimp only
    split_ifs
    exacts [(pays_safely _).mono (Nat.zero_le _), pays_safely _, trivial]
theorem pays_seeds (l : Link G) (L : List ℕ) (d : ℕ → Pair) : Pays gain (l.discloseSeeds true L d) (L.length * 8) Any :=
  Pays.map (T := Any) ((pays_mapM (fun _ => by exact pays_safely _) L).mono (sum_le (fun _ => by
    simp only [gain]; split_ifs <;> simp [fixed]) L))
theorem pays_keys (l : Link G) (keys) : Pays gain (l.discloseKeys true keys) ((l.task.partners l.party).length * 84) Any := by
  have e (i j : Party G) (a : PairStreams) : ((uses.flatMap fun u => [Disclosure.draws (l.streamId i j u false) fun n => (a u n).1.val,
      .draws (l.streamId i j u true) fun n => (a u n).2.val]).map fixed).sum = 42 := by
    rw [← sum_uses]; generalize uses = L
    induction L with
    | nil => rfl
    | cons u L ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, ih]; simp [fixed, Link.streamId]
  exact Pays.map (T := Any) ((pays_mapM (fun _ => by exact pays_safely _) _).mono (sum_le (fun _ => by
    simp only [gain, if_true, List.map_append, List.sum_append, e, le_refl]) _))
theorem pays_pads (l : Link G) : Pays gain (l.pads true) 0 Any :=
  Pays.map (T := Any) ((pays_mapM (c := fun _ => 0 + 0) (fun _ => Pays.two _ (pays_safely _) (pays_safely _)) _).mono (by simp))
theorem pays_repad (l : Link G) : Pays gain (l.repad true) 0 Any :=
  have s (y j) : Pays gain (l.signed y j) (0 + 0) Any := Pays.two _ (pays_safely _) (pays_safely _)
  Pays.map (T := Any) ((pays_mapM (c := fun _ => 0) (fun j => (s _ j).bind (m := 0)
    (fun _ _ => Pays.map (T := Any) (by split_ifs; exacts [s _ j, trivial])) le_rfl) _).mono (by simp))
def load : Vault G → ℕ
  | .step l .. => ((l.task.partyList ++ l.task.receiverList).erase l.party).length * 84
  | .abort l => l.seeds.length * 8 + (l.task.partners l.party).length * 84 | .audit l _ => l.audited.card * 8 | _ => 0
theorem vault_pays (x : Vault G) : Pays gain (x.answer true) (load x) Any := by
  cases x with
  | ora z => exact pays_bare _
  | count => exact Pays.map (T := Any) (pays_bare _)
  | look => exact Pays.map (T := Any) (pays_bare _)
  | start j t => exact pays_bare _
  | sign c ts msg => exact pays_bare _
  | peek c r => exact pays_bare _
  | owed l => exact pays_repad l
  | fastSign l c ts msg => exact (pays_pads l).bind (m := 0) (fun _ _ => pays_bare _) le_rfl
  | sec y free => cases y <;> first | exact pays_safely _ | cases free
  | step l r p =>
    show Pays _ (l.runBelow.elim _ _) _ _
    rcases l.runBelow with e | e
    · refine (pays_mapM (c := fun _ => 42 + 42) (fun j => Pays.two _ (pays_arc ..) (pays_arc ..)) _).bind (m := 0) (fun _ _ => ?_)
        ((sum_le (n := 84) (fun _ => le_rfl) _).trans (Nat.mul_le_mul_right _ (List.length_filter_le ..)))
      simp only [not_true, and_false, if_false]
      exact pays_bare _
    · dsimp only [Sum.elim_inr]
      split_ifs
      exacts [(pays_pads l).bind (m := 0) (fun _ _ => pays_bare _) (Nat.zero_le _), (pays_bare _).mono (Nat.zero_le _)]
  | abort l =>
    show Pays _ (match l.runBelow with | .inl e => _ | _ => _) _ _
    rcases l.runBelow with e | e
    · refine (pays_bare _).bind (fun y _ => ?_) (Nat.zero_add _).le
      rcases y with _ | _ | _ | ⟨keys, d⟩ <;> try trivial
      exact (Pays.two _ (pays_seeds ..) (pays_keys ..)).mono (by simp [load])
    · trivial
  | audit l b => exact (pays_seeds ..).mono (by simp [load])
end MoulinHelped.Counted.Forgery.Room
