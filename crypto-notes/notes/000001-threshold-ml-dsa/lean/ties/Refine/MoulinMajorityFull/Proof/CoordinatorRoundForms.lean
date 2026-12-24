import Refine.MoulinMajorityFull.Proof.CoordinatorPlan
open MoulinMajority MoulinMajority.ByteBlame MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Finset Shared.Games Moulin.Proof Common
open MoulinMajority.ByteBlame (taking sentForm)
open MoulinMajority.ByteBlame.Road (Batch Fitted WordFits split)
open MoulinMajority.Linking MoulinMajority.Linking.Keep
variable {G : Setup} {α β σ : Type} {X : Tables} {b : Board G} {l : Link G} {j : Party G} {m : Party G → ByteBlame.Parts G}

theorem split_congr {n n' : MoulinMajority.Field G → ℕ} : ∀ (F : List (MoulinMajority.Field G)), (∀ f ∈ F, n f = n' f) → ∀ q, split n F q = split n' F q
  | [], _, _ => rfl
  | f :: F, h, q => by
    rw [split, split, h f List.mem_cons_self, split_congr F fun g u => h g (List.mem_cons_of_mem _ u)]
theorem Board.On.parts (h : b.On l) (j : Party G) (d : Bytes) : b.parts l.task j d = ByteBlame.parts l j d := by
  have e : b.parts l.task j d = (cutBy (b.fields.flatMap (sentForm (bareLink l.task b.n j) j)) d).map
      (split (fun f => (sentForm (bareLink l.task b.n j) j f).length) b.fields) :=
    congrArg (Option.map · _) (funext fun q => (Road.fold_split _ _ [] q).trans (List.nil_append _))
  rw [e, Road.parts_eq, h.fields, List.flatMap_congr (h.form j)]
  exact congrArg (Option.map · _) (funext (split_congr _ fun f u => by rw [h.form j f u]))
theorem Board.On.common (h : b.On l) {m word given} (sp : Speaks b l.task m word) : b.common l.task m = (ByteBlame.formReply l m word given).common := by
  rw [Board.common, h.fields]
  exact List.flatMap_congr fun ⟨f, n⟩ u => by
    have e := sp f (h.fields ▸ List.fst_mem_of_mem_zipIdx u)
    cases f <;> first | rfl | exact e.symm
theorem Board.On.own (h : b.On l) (m word j) : b.own l.task m j = (ByteBlame.formReply l m word (b.gives l.task m)).own j := by
  rw [Board.own, h.fields]
  exact List.flatMap_congr fun ⟨f, n⟩ u => by cases f <;> rfl
theorem targets_old (hb : Batch l.task) {f} (h : f ∈ l.fields) {i} (u : j ∈ f.targets l.task i) : j ∈ l.task.parties := by
  have p := Road.batch_plain hb h
  refine mem_olds.1 ?_
  cases f <;> first | exact p.elim | exact (List.not_mem_nil u).elim | exact List.mem_of_mem_erase u | skip
  · rename_i d
    have := (List.mem_filter.1 u).1
    have new : l.task.receivers = ∅ := by obtain ⟨-, h⟩ := hb; revert h; cases l.task <;> simp [Task.receivers]
    cases d
    · exact dealers_sub this
    · simpa [Task.holders, new, Task.partyList] using this
  · exact p.2.1 (List.mem_of_mem_erase u)
theorem pack_zero (q : Bool) (v : Vals) : MoulinMajority.pack [(q, 0)] v = [] := List.eq_nil_of_length_eq_zero ((Byte.pack_length _ _).trans (by cases q <;> rfl))
theorem own_outside (hb : Batch l.task) (word given) (u : j ∉ l.task.parties) : (ByteBlame.formReply l m word given).own j = [] := by
  refine List.flatMap_eq_nil_iff.2 fun ⟨f, n⟩ e => List.flatMap_eq_nil_iff.2 fun i c => ?_
  have m := List.fst_mem_of_mem_zipIdx e
  by_cases pk : ∃ n, f = .packed n
  · obtain ⟨e', rfl⟩ := pk
    refine List.flatMap_eq_nil_iff.2 fun x _ => ?_
    have out (d) : j ∉ holders l.task d := fun z => u (by
      unfold holders at z; split_ifs at z; exacts [l.task.keepers_subset ((mem_sort _).1 z), (mem_sort _).1 z])
    have : gotAt l.task j e' x = [] := List.filter_eq_nil_iff.2 fun g _ z => by
      have z := of_decide_eq_true z
      split_ifs at z
      exacts [out _ (List.mem_rotate.1 (List.mem_of_mem_take z)), out _ (List.mem_rotate.1 (List.mem_of_mem_drop z))]
    show MoulinMajority.pack [(x.2.1, (gotAt l.task j e' x).length)] _ = []
    rw [this]; exact pack_zero _ _
  · exact (u (targets_old hb m ((Road.mem_sources fun n e => pk ⟨n, e⟩).1 c).2)).elim
def isCommit (f : MoulinMajority.Field G) : Bool := f matches .echo "locked" ..
theorem readers_eq (b : Board G) (t : MoulinMajority.Task G) : b.readers t = if b.fields.any isCommit then t.afterCommit.partyList else t.partyList := rfl
theorem committed_alone (hb : Batch l.task) (h : l.fields.any isCommit = true) :
    l.fields = [.echo "locked" l.task.partyList l.task.afterCommit.partyList] := by
  obtain ⟨f, m, e⟩ := List.any_eq_true.1 h
  by_cases tr : l.attempts = 0
  · have := Road.batch_fields hb tr f m
    cases f <;> try (cases e; done)
    rename_i w _ _ _ _
    obtain rfl : w = "locked" := by unfold isCommit at e; split at e <;> simp_all
    have n := this.2 rfl
    obtain ⟨S, key, ⟨K, _ | k, w⟩, ht⟩ := hb.form <;> rw [Link.fields, if_pos tr, n, ht] <;> rfl
  · rw [Link.fields, if_neg tr] at m
    have : (onlineRounds l.task l.attempts l.live l.taken).all (fun F => !F.any isCommit) = true := rfl
    have := Keep.mem_getD (P := fun F => (!F.any isCommit) = true) (List.all_eq_true.1 this) rfl (n := l.n - l.start)
    rw [List.any_eq_true.2 ⟨f, m, e⟩] at this; cases this
theorem own_unread (hb : Batch l.task) (h : b.On l) (word given) (u : j ∉ b.readers l.task) : (ByteBlame.formReply l m word given).own j = [] := by
  rw [readers_eq] at u
  split_ifs at u with c
  · have F := committed_alone hb (h.fields ▸ c)
    simp only [ByteBlame.formReply, F, List.zipIdx_cons, List.zipIdx_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    exact List.flatMap_eq_nil_iff.2 fun i z => (u (List.mem_of_mem_erase ((Road.mem_sources fun _ c => by cases c).1 z).2)).elim
  · exact own_outside hb _ _ (mt mem_olds.2 u)
theorem idle_reads (hb : Batch l.task) (h : b.On l) (a : j ∈ l.task.parties) (n : ¬ b.Awaits l.task j) : j ∈ b.readers l.task := by
  rw [readers_eq]
  split_ifs with c
  · exact (n ⟨.echo "locked" l.task.partyList l.task.afterCommit.partyList, by rw [h.fields, committed_alone hb (h.fields ▸ c)]; exact List.mem_singleton_self _, mem_olds.2 a⟩).elim
  · exact mem_olds.2 a
theorem Board.On.brings (h : b.On l) (hm : Fitted l m) : b.Brings l.task (b.cargo l.task m) :=
  ⟨m, fun j => (hm j).imp_left fun ⟨d, e⟩ => ⟨d, (h.parts j d).trans e⟩, rfl⟩
theorem cutCommon_formed (hb : Batch l.task) (hm : Fitted l m) {word given} (w : WordFits l word) :
    cutCommon l (ByteBlame.formReply l m word given).common = ⟨Road.csOf' l m word, []⟩ := by
  obtain ⟨a, c⟩ := Road.cut_zip _ (fun x : MoulinMajority.Field G × Option (Party G) × Form × ℕ => x.2.2) (fun x => (x.1, x.2.1))
    (Road.cs_fit hb hm w)
  simp only [cutCommon, Road.cs_keys' (m := m) (word := word), Road.common_eq, a, Option.getD_some, c,
    Road.csOf']

namespace Lifted
theorem computes_hashAt (w y) : Computes X (hashAt w y) (X.hashed w y) := (computes_fn _).map _
theorem computes_gAt (w y) : Computes X (gAt w y) (X.gOf w y) := computes_fn _
theorem computes_up {p : Prg α} {a} (h : Computes X p a) {f : α → AtRunState G β} {D y} (u : Computes X ((f a).run D) y) :
    Computes X ((up p >>= f).run D) y := (h.bind (f := fun a => pure (a, D)) (computes_pure _)).bind u
theorem computes_ite {c : Prop} [Decidable c] {p q : Prg α} {a a'} (h : Computes X p a) (h' : Computes X q a') :
    Computes X (if c then p else q) (if c then a else a') := by split_ifs <;> assumption
theorem evals_ite_bind {c : Prop} [Decidable c] {p q : ByteBlame.Coordinator G α} {f : α → ByteBlame.Coordinator G β} {a a' y} (h : Evals X p a)
    (h' : Evals X q a') (u : Evals X (f (if c then a else a')) y) : Evals X (if c then p >>= f else q >>= f) y := by
  split_ifs at u ⊢
  exacts [h.bind u, h'.bind u]
end Lifted
open Refine.MoulinMajorityFull.Coordinator.Lifted

theorem forms : Forms := by
  intro G k X b l i m word hs h hm w sp v
  have hb := hs.batch
  have cut := Road.cut_formed hb hm w (l' := l) (given := b.gives l.task m) rfl rfl
  refine ⟨h.common sp, h.own m word, fun j => own_unread hb h _ _, h.brings hm, fun _ => by rw [cutCommon_formed hb hm w, cut]; rfl, ?_⟩
  rintro D spread rfl - last
  let x : Cut G := ⟨Road.csOf' D.l m word, Road.psOf D.l m (b.gives D.l.task m) D.l.party⟩
  let rid := if D.l.n = 0 then X.hashed "rid" (D.l.parts ++ D.l.task.partyList.map x.bytes) else D.l.sid
  let dg := X.hashed "view" [if D.l.n = 0 then rid else D.l.digest, b.common D.l.task m]
  let a : MoulinMajority.Stream := if D.l.n + 1 = 3 then X.gOf "audit" [rid, x.word] else 0
  let l₁ : Link G := { D.l with sid := rid, n := D.l.n + 1, digest := dg }
  let r := l₁.common x ⟨fun _ => [], [], [], [], []⟩ a (b.common D.l.task m)
  refine ⟨{ l₁ with ditherSalt := if l₁.n = 2 then x.word else l₁.ditherSalt, audited := if l₁.n = 3 then r.audited else l₁.audited }, r, x, ?_, ?_⟩
  · unfold taking
    rw [cut, show v.common = b.common D.l.task m from (h.common sp).symm]
    refine evals_ite_bind (evals_hashAt _ _) (evals_pure _) ((evals_hashAt _ _).bind ?_)
    exact evals_ite_bind (evals_gAt _ _) (evals_pure _) (evals_pure _)
  · have br := h.brings hm
    have cc : cutCommon D.l (b.cargo D.l.task m).common = ⟨x.cs, []⟩ := by
      rw [show (b.cargo D.l.task m).common = v.common from h.common sp]; exact cutCommon_formed hb hm w
    intro held
    unfold RunState.landing Cargo.got
    simp only [StateT.run_bind, StateT.run_get, pure_bind, unstow_stow]
    rw [if_neg (not_not.2 br), last, if_neg Bool.false_ne_true, cc]
    refine computes_up (computes_ite (computes_hashAt _ _) (computes_pure _)) (computes_up (computes_hashAt _ _) ?_)
    refine computes_up (computes_ite (computes_gAt _ _) (computes_pure _)) ?_
    exact computes_pure _
end Refine.MoulinMajorityFull.Coordinator
