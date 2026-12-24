import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Circuit.Proof.Fidelity.BuiltPlay
import Aggregate.Circuit.Proof.Fidelity.InnerWords
import Aggregate.Circuit.Proof.Fidelity.ShownRead
import Aggregate.Circuit.Statement.Fidelity.Instance
open Aggregate.Iop.Events Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fields Aggregate.Iop.KeyLists Aggregate.Iop.MessageClaim Aggregate.Iop.Oracle

open Classical Finset Aggregate.Circuit
open Aggregate.Iop.Oracle Aggregate.Iop.Placement Aggregate.Iop.Compile Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Transcript
open Aggregate.Iop.Fidelity.Shown (System Doms sorts input label base foldReader texts Agrees unit)
open Aggregate.Iop.Fidelity.PinsTie (Row)
open Aggregate.Iop.Fidelity.Pinned (Rest)
open Aggregate.Iop.Fidelity.Tie (read placement)
open Aggregate.Iop.Fidelity.Built (asked hashed cell indexDig chained agrees_asked shortLog_view shortPath_iff)
open Aggregate.Iop.CompileOuter (Words)
open Aggregate.Iop.Entries (Bytes)
open Aggregate.Iop.KeyLists (Lst Salt Solver)
open Aggregate.Iop.Mod.Scheme (Fixed Bundle Refuses build closedForm)
open Aggregate.Iop.Mod.Fidelity.End

namespace Aggregate.Iop.Mod.Fidelity.KeyTable

open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] Shown.System.whole

def Sized (y : All.Circuit) (x : Row) : Prop :=
  y.S.lty = 4 ∧ y.payload = 36 + 4 * (y.S.mu + y.S.m + 6) ∧ x.pins.n = y.c.n ∧
    y.c.coms = 1 + 7 * 2 ^ x.pins.capLog

instance (y : All.Circuit) (x : Row) : Decidable (Sized y x) := by
  unfold Sized; infer_instance

theorem bytes_eq : bytes = [16, 18, 20, 22, 24, 26, 28, 30, 48, 50, 52, 54] := by decide

theorem circuit_of (b : ℕ) (hb : b ∈ bytes) : ∃ y x, All.circuitOf b = some y ∧
    classes.find? (fun x => x.c.n = y.c.n) = some x ∧ x.c = y.c ∧ Sized y x := by
  rw [bytes_eq] at hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, _, rfl, rfl, rfl, by decide⟩

theorem mem_bytes {b : Cls} (h : Scheme.table.lookup b.val ≠ none) : b.val ∈ bytes := by
  rw [bytes_eq]
  revert b
  decide +kernel

theorem system_parts {name file b} {s : Shown.System Rest} (hb : b ∈ bytes)
    (h : system name file b = some s) : ∃ y x, All.circuitOf b = some y ∧ x ∈ classes ∧
      s.kind = kind x ∧ s.pinned.ln = x.c.n ∧ s.whole = All.whole ops Q.limb y {} ∧
      s.ran = fun X σ o => Top.runOf X embAlg σ (All.top y.c y.S) (Pinned.opened σ) o.rest := by
  obtain ⟨y, x, h1, h2, hc, h4, hp, hn, hm⟩ := circuit_of b hb
  simp only [system, h1, h2, Option.bind_some] at h
  obtain ⟨c, -, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨L, -, e⟩ := Option.map_eq_some_iff.1 h
  have d : s.dims = y.dims := by
    rw [← e]
    show (⟨y.height, 2 ^ x.pins.n / 64, y.k, 1 + 7 * 2 ^ x.pins.capLog,
      36 + 4 * (y.S.mu + y.S.m + 6), x.c.descPre⟩ : Dims) = _
    rw [hn, ← hm, ← hp, hc]; rfl
  have st : s.stack = y.S := by
    rw [← e]
    show (⟨y.S.mu, y.S.m, 4⟩ : Stack) = _
    rw [← h4]
  have v : s.verify = All.verify ops Q.limb y 0 := by rw [← e]
  have z : s.pinned.Cz = y.cz := by rw [← e]
  refine ⟨y, x, h1, List.mem_of_find?_eq_some h2, by rw [← e], by rw [← e, hc], ?_, by rw [← e]⟩
  unfold Shown.System.whole All.whole
  rw [d, st, v, z]
  rfl

theorem short_of {b y} (hc : All.circuitOf b = some y) (hs : Built.small b = true)
    {p : Shown.Play Rest} (hw : p.y.whole = All.whole ops Q.limb y {})
    (hr : p.y.ran = fun X σ o => Top.runOf X embAlg σ (All.top y.c y.S) (Pinned.opened σ) o.rest)
    {l} (hl : p.y.whole.1.1[p.c]? = some l) : Built.Short p l := by
  unfold Built.small at hs
  rw [hc] at hs
  dsimp only at hs
  rw [← hw] at hs
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨a, b'⟩, c⟩, d⟩ := hs.2 l (List.mem_of_getElem? hl)
  have e : (p.y.ran (Shown.unit p.u) p.σ l.left).opened =
      (l.left.rest.1.opened ++ l.left.rest.1.rest.opened).map (Paths.Opn.read p.σ) := by
    rw [hr, List.map_append]; rfl
  have f : (p.y.ran (Shown.unit p.u) p.σ l.left).last = view (Shown.unit p.u) p.σ l.left.rest.2.2.2 := by
    rw [hr]; rfl
  refine ⟨hl, shortPath_iff a, f ▸ shortLog_view b', by rw [e, List.length_map]; exact c,
    fun o ho => ?_, shortLog_view hs.1⟩
  rw [e] at ho
  obtain ⟨o', ho', rfl⟩ := List.mem_map.1 ho
  exact (shortPath_iff (d o' ho')).map _

theorem tag_eq : doms.tag = PinsTie.doms.tag := (show doms.tag = 1 from rfl).trans rfl

theorem msgList_eq : doms.msgList = PinsTie.doms.msgList := (show doms.msgList = 0x29 from rfl).trans rfl

theorem base_congr {d d' : Doms} (h1 : d.tag = d'.tag) (h2 : d.msgList = d'.msgList) :
    (base d).msgLab = (base d').msgLab ∧ (base d).code = (base d').code :=
  ⟨congrArg₂ label h1 h2, rfl⟩

theorem playCells_eq (p : Shown.Play Rest) :
    playCells p = Built.playCells p := by
  obtain ⟨a, b⟩ := base_congr tag_eq msgList_eq
  unfold playCells Built.playCells
  rw [a, b]

theorem recorded_eq {β : Type} (D : Compressed.DB (Oracle.Cell sorts) sorts.Val) (p : Shown.Play β) :
    Shown.Recorded doms D p = Shown.Recorded PinsTie.doms D p := by
  unfold Shown.Recorded
  rw [tag_eq]

theorem digest_of {β : Type} {ys : List (Shown.System β)} {A : List (Oracle.Cell sorts)} {s : sorts.Salt}
    {w : List Word} (hs : List.ofFn s = inK w) {ρ : MsgList} (h1 : ∀ m ∈ ρ, m.length ≤ 207)
    (h2 : ρ.length ≤ 4096)
    (hA : Cell.hash s (base doms).msgLab ((base doms).code (texts ρ)) ∈ A) :
    digOf (game ys doms) (asked limbs A) s (base doms).msgLab ((base doms).code (texts ρ)) =
      some fun i : Fin 7 => Fields.word (KeyLists.wd (Ran.num ((hashed limbs
        (fun j => Fields.word (w.getD j 0).val) 1 doms.msgList
        ((code ρ).map fun w => Fields.word w.toNat)).getD i 0))).val := by
  have e : (fun j : Fin 7 => Fields.word (w.getD j 0).val) = s := funext fun j => by
    have := congrArg (fun l => l.getD j 0) hs
    rw [inK, getD_word] at this
    rw [← this, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  have len := Shown.code_length ρ h1
  have c : ((base doms).code (texts ρ)).1 = (code ρ).map fun w => Fields.word w.toNat := by
    show (input _).1 = _
    rw [Shown.End.texts_val ρ h1, Shown.input_val (by rw [List.length_map]; omega)]
  rw [digOf, asked, if_pos hA, Option.map_some]
  refine congrArg some (funext fun i => ?_)
  show (if i.val < 7 then hashT limbs (Shown.wide s) doms.msgList (Fields.word 1)
    ((base doms).code (texts ρ)).1 i else 0) = Fields.word (Ran.num _ % 2 ^ 64)
  rw [if_pos i.2, Nat.mod_eq_of_lt (Shown.num_lt _), Shown.word_num, c, e, hashed,
    List.getD_eq_getElem _ _ (by simp), List.getElem_map, List.getElem_range]

variable {Nw : ℕ} (F₀ : Scheme.Fixed Nw) (file : ℕ → List UInt8) (P : ℕ → Tie.Cert) (sol : Solver)

theorem fixed_closed : ∃ G : Scheme.Fixed Nw, fixed F₀ file P sol = closedForm G sol := ⟨_, rfl⟩

theorem fixed_fields : let F := fixed F₀ file P sol
    F.absent = F₀.absent ∧ F.eA = F₀.eA ∧
    (∀ keys ms σ i, F.root keys ms σ i = let c := regCall limbs F₀ keys ms σ
      KeyLists.wd (Ran.num ((indexDig limbs c c.depth 0).getD i 0))) ∧
    ∀ s code i, F.dig s code i = KeyLists.wd (Ran.num ((hashed limbs
      (fun j => Fields.word (s.getD j 0).val) 1 doms.msgList
      (code.map fun w => Fields.word w.toNat)).getD i 0)) := by
  have a : ∀ (F : Scheme.Fixed Nw) r d m c,
      let G := closedForm { F with root := r, dig := d, Ms := m, clear := c } sol
      G.absent = F.absent ∧ G.eA = F.eA ∧ G.root = r ∧ G.dig = d :=
    fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨h1, h2, h3, h4⟩ := a F₀ _ _ _ _
  unfold fixed
  exact ⟨h1, h2, fun keys ms σ i => congrFun (congrFun (congrFun (congrFun h3 keys) ms) σ) i,
    fun s code i => congrFun (congrFun (congrFun h4 s) code) i⟩

theorem regCall_congr {F G : Scheme.Fixed Nw} (h1 : F.absent = G.absent) (h2 : F.eA = G.eA) (keys ms σ) :
    regCall limbs F keys ms σ = regCall limbs G keys ms σ := by
  unfold regCall tree shard
  rw [h1, h2]

end Aggregate.Iop.Mod.Fidelity.KeyTable
