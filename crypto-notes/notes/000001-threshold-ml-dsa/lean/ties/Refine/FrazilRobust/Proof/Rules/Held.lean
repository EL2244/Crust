import Refine.FrazilRobust.Proof.Party.Fit
import Refine.FrazilRobust.Proof.Ahead
import Refine.FrazilRobust.Proof.Audited
/-! # The ends of a part on a list or on the batch in work -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.ahead (Ahead)
variable {M N : Memory}

/-- o' has the items, the view and the terms of o. -/
def Touch (o o' : Opened) : Prop := o' = { o with bodies := o'.bodies, quarrel := o'.quarrel, signed := o'.signed } ∧
  o'.bodies.map (·.terms) = o.bodies.map (·.terms) ∧ (¬ o.held → ∀ g j, FitList g j o → FitList g j o')
theorem Touch.refl (o : Opened) : Touch o o := ⟨rfl, rfl, fun _ _ _ => id⟩
theorem terms_modify (l : List Sealed) (i : ℕ) {f : Sealed → Sealed} (hf : ∀ b, (f b).terms = b.terms) : (l.modify i f).map (·.terms) = l.map (·.terms) :=
  List.ext_getElem? fun j => by
    simp only [List.getElem?_map, List.getElem?_modify, Option.map_eq_map, Option.map_map]
    congr 1; funext a; by_cases c : i = j <;> simp [c, hf]
/-- A move on a list and the holder touches the list and changes the signer. -/
def Light (h : holder.Holder) (o : Opened) (x : Move Bytes (Opened × holder.Holder)) : Prop :=
  ∀ y, x = .ok y → Touch o y.2.1 ∧ y.2.2 = { h with signer := y.2.2.signer, crew := y.2.2.crew }
theorem Light.andThen {α : Type} {h o} {c : Calling α} {f} (q : ∀ a, c.run = .ok (.ok a) → Light h o (f a)) : Light h o (c.andThen (o, h) f) := fun y e => by
  obtain ⟨_ | a, u, v⟩ := ok_of_bind e
  · cases ok_inj v; exact ⟨.refl o, rfl⟩
  · exact q a u y v
theorem light_lanes {h} {o : Opened} (ho : o.held) (n v) : Light h o (Calling.andThen (tried (o.lanesOn h n v)) (o, h) fun y => .ok (.ok y.1, y.2, h)) :=
  .andThen fun a e y u => by
    cases ok_inj u
    have e : o.lanesOn h n v = some (.ok a) := tried_ok e
    simp only [Opened.lanesOn, Lists.tbind_ok, pure_ok] at e
    obtain ⟨_, -, _, -, _, -, rfl⟩ := e
    exact ⟨⟨rfl, terms_modify _ _ fun _ => rfl, (absurd ho ·)⟩, rfl⟩

variable [X : Ext] {aes : Cipher}
theorem own_holder {h b more s A y} (e : ownAccount aes h b more s A = .ok y) : y.2 = { h with signer := y.2.signer, crew := y.2.crew } := by
  obtain ⟨_ | _, -, v⟩ := ok_of_bind e
  · cases ok_inj v; rfl
  · obtain ⟨_, -, w⟩ := ok_of_bind v
    cases ok_inj w; rfl
theorem light_account (h) (o : Opened) (n) : Light h o (o.account aes h n) := .andThen fun _ _ y u => by
  obtain ⟨z, v, rfl⟩ := map_ok u
  refine ⟨⟨rfl, terms_modify _ _ fun _ => rfl, fun _ g j f => ⟨f.tale, f.seats, f.work, ⟨by simpa using f.bodies.1, fun b hb => ?_⟩, f.sent, f.quarrel⟩⟩, own_holder v⟩
  rcases mem_modify hb with q | ⟨c, q, rfl⟩
  exacts [f.bodies.2 b q, f.bodies.2 c (List.mem_of_getElem? q)]
theorem light_sign (h) (o : Opened) (l r) : Light h o (o.sign aes h l r) := .andThen fun _ _ y u => by
  obtain ⟨z, -, rfl⟩ := map_ok u
  exact ⟨⟨rfl, rfl, fun _ g j f => ⟨f.tale, f.seats, f.work, f.bodies, f.sent, f.quarrel⟩⟩, rfl⟩
theorem light_dispute (h) {o : Opened} (ho : o.held) (b) : Light h o (o.dispute aes h b) := .andThen fun _ _ y u => by
  obtain ⟨⟨_ | _, z⟩, v, w⟩ := ok_of_bind u
  · cases ok_inj w; exact ⟨.refl o, own_holder v⟩
  · obtain ⟨_ | _, -, w⟩ := ok_of_bind w <;> cases ok_inj w
    exacts [⟨.refl o, rfl⟩, ⟨⟨rfl, rfl, (absurd ho ·)⟩, own_holder v⟩]
omit X in
theorem onHeld_ends {i o f} (e : M.lists[i]? = some o) (l : Light M.holder o (f M.holder o)) : Ends (onHeld i f) M fun _ N =>
    ∃ o' s c, Touch o o' ∧ N = { M with lists := M.lists.set i o', holder := { M.holder with signer := s, crew := c } } := fun _ _ u => by
  change M.lists[i]?.elim _ _ = _ at u
  rw [e] at u
  obtain ⟨y, v, w⟩ := map_ok u
  cases w
  exact ⟨_, y.2.2.signer, y.2.2.crew, (l y v).1, by rw [← (l y v).2]⟩

/-- The showing in b is true for o. -/
def True' (o : Opened) (b : Bytes) : Prop := ∃ a ∈ o.bodies[byteIn b 0]?, a.accept = (b.drop 1).take 32
omit X in
theorem showing_ends {i o b} (e : M.lists[i]? = some o) : Ends (showing i b) M fun r N => match r with
    | .ok _ => True' o b ∧ N = M.close i (some (byteIn b 0 + 1))
    | .error _ => N = M.close i none := by
  unfold showing
  refine .get (.becomes ?_)
  by_cases c : True' o b
  · rw [if_pos ⟨o, e, c⟩, test_pos ⟨o, e, c⟩]
    exact .bind (fun r t => r = .ok () ∧ t = _) (.last fun _ u => ⟨(ok_inj u).symm, rfl⟩) (fun _ _ q => nomatch q.1) fun _ _ q => .pure ⟨c, q.2⟩
  · have n : ¬ ∃ o ∈ M.lists[i]?, ∃ a ∈ o.bodies[byteIn b 0]?, a.accept = (b.drop 1).take 32 := fun ⟨z, a, q⟩ => by cases e.symm.trans a; exact c q
    rw [if_neg n]
    exact .test (fun _ => rfl) (absurd · n)
/-- List i closes, with these positions kept, and is touched. -/
def Closed (M : Memory) (i : ℕ) (o : Opened) (keep : Option ℕ) (N : Memory) : Prop :=
  ∃ o' s c, Touch o.shut o' ∧ N = { M.close i keep with lists := (M.close i keep).lists.set i o', holder := { M.holder with signer := s, crew := c } }
omit X in
theorem close_at {i o} (e : M.lists[i]? = some o) (keep) : (M.close i keep).lists[i]? = some o.shut ∧ (M.close i keep).holder = M.holder := by
  rw [close_eq e]; simp [(List.getElem?_eq_some_iff.1 e).1]
omit X in
theorem closed {i o} (e : M.lists[i]? = some o) (keep) : Closed M i o keep (M.close i keep) :=
  ⟨o.shut, M.holder.signer, M.holder.crew, .refl _, by rw [close_eq e]; simp⟩
theorem onList_ends {i o} (kind b) (e : M.lists[i]? = some o) : Ends (onList aes i kind b) M fun r N =>
    (∃ y, kind = 9 ∧ ¬ o.held ∧ o.step aes M.holder M.shelf (byteIn b 0) b.tail = some (.ok y) ∧ N = { M with lists := M.lists.set i y.2.1, shelf := y.2.2 }) ∨
    (kind ∈ [10, 13, 14] ∧ True' o b ∧ Closed M i o (some (byteIn b 0 + 1)) N) ∨
    (Closed M i o none N ∧ (kind = 9 → o.held → r = .error .Malformed) ∧ (kind = 13 ∨ kind = 14 → ∃ e, r = .error e)) ∨
    (kind = 16 ∧ ∃ o' s c, Touch o o' ∧ N = { M with lists := M.lists.set i o', holder := { M.holder with signer := s, crew := c } }) ∨
    kind = 12 ∧ N = { M.close i none with lists := (M.close i none).lists.eraseIdx i } := by
  unfold onList
  refine .get ?_
  rw [e, rich_some]
  refine .bind (fun r t => r = .ok o ∧ t = M) (.last fun _ u => ⟨(ok_inj u).symm, rfl⟩) (fun _ _ q => nomatch q.1) ?_
  rintro _ _ ⟨⟨⟩, ⟨⟩⟩
  have held {keep f} (l : Light M.holder o.shut (f M.holder o.shut)) : Ends (onHeld i f) (M.close i keep) fun _ => Closed M i o keep :=
    (onHeld_ends (close_at e keep).1 ((close_at e keep).2 ▸ l)).mono fun _ _ q => by rwa [(close_at e keep).2] at q
  refine .ite (fun c => .bind (fun r t => t = M ∧ ∃ y, r = .ok y ∧ o.step aes M.holder M.shelf (byteIn b 0) b.tail = some y)
    (.last fun _ u => have ⟨y, a, q⟩ := rich_ok u; ⟨rfl, y, q, a⟩) (fun _ _ ⟨_, _, q, _⟩ => nomatch q) ?_) fun c9 => .ite (fun c => .map ?_) fun _ =>
    .ite (fun c => ?_) fun c13 => .ite (fun c => .map ?_) fun c14 => .ite (fun c => ?_) fun _ => .becomes (.ite (fun c => ?_) fun _ => .map (.last fun r u => ?_))
  · rintro y _ ⟨⟨⟩, _, ⟨⟩, q⟩
    cases y
    · exact .becomes (.throw (.inr (.inr (.inl ⟨closed e _, fun _ z => absurd z c.2.2, fun _ => ⟨_, rfl⟩⟩))))
    · exact .becomes (.pure (.inl ⟨_, c.1, c.2.2, q, rfl⟩))
  · refine (showing_ends e).mono fun r t q => .inr ?_
    cases r
    · exact .inr (.inl ⟨q ▸ closed e _, by omega, by omega⟩)
    · exact .inl ⟨by simp [c.1], q.1, q.2 ▸ closed e _⟩
  · exact .bind _ (showing_ends e) (fun _ _ q => .inr (.inr (.inl ⟨q ▸ closed e _, by omega, fun _ => ⟨_, rfl⟩⟩))) fun _ _ q =>
      q.2 ▸ (held (light_lanes rfl _ _)).mono fun _ _ z => .inr (.inl ⟨by simp [c.1], q.1, z⟩)
  · refine (showing_ends e).mono fun r t q => .inr ?_
    cases r
    · exact .inr (.inl ⟨q ▸ closed e _, by omega, fun _ => ⟨_, rfl⟩⟩)
    · exact .inl ⟨by simp [c.1], q.1, q.2 ▸ closed e _⟩
  · exact (onHeld_ends e (light_sign _ _ _ _)).mono fun _ _ q => .inr (.inr (.inr (.inl ⟨c.1, q⟩)))
  · rw [if_neg (by omega)]
    exact (held (light_dispute _ rfl _)).mono fun _ _ z => .inr (.inr (.inl ⟨z, by omega, by omega⟩))
  · split
    · exact .inr (.inr (.inr (.inr ⟨‹_›, rfl⟩)))
    · refine .inr (.inr (.inl ⟨closed e _, fun a _ => ?_, fun a => ⟨.Malformed, ?_⟩⟩)) <;> obtain ⟨z, -⟩ | ⟨-, rfl⟩ := test_ok u <;> first | omega | rfl

/-! ## The batch in work -/
/-- The memory stays, no run starts, the state fits again and the signer alone changes. -/
def Calmed (aes : Cipher) (b t : Bench) : Prop := Near b t ∧ (Sound aes → FitHolder b.holder → FitBench b → FitBench t) ∧
  t.holder = { b.holder with signer := t.holder.signer, crew := t.holder.crew }
omit X in
theorem flags {b : Bench} (f : FitBench b) (l s p) : FitBench { b with work := { b.work with late := l, single := s, proved := p } } :=
  ⟨f.shelf, ⟨f.source.1, fun _ e => by cases e; exact f.source.2 b.work rfl⟩, f.nonces, f.kits, f.audited, f.stage⟩
theorem Calmed.refl (b : Bench) : Calmed aes b b := ⟨.refl b, fun _ _ => id, rfl⟩
omit X in
theorem stock_of {b : Bench} (f : FitBench b) : ∃ st : stock.Stock, st.val = b.shelf :=
  ⟨Script.vec b.shelf, toVec_le (f.shelf.1.trans (by have := @usize_big; omega))⟩
theorem summing_ends (v) (b : Bench) : Ends (summing aes v) b fun _ => Calmed aes b :=
  .get (.test (fun _ => .refl b) fun _ => .test (fun _ => .refl b) fun _ => .becomes (.map (.last fun _ _ =>
    ⟨.refl b, fun _ _ f => flags f _ _ _, rfl⟩)))
theorem keying_ends (v) (b : Bench) : Ends (keying aes v) b fun _ => Calmed aes b :=
  .get (.test (fun _ => .refl b) fun _ => .becomes (.pure ⟨.refl b, fun _ _ f => flags f _ _ _, rfl⟩))
theorem asking_fit {v} {b t : Bench} {r} (hX : Sound aes) (hh : FitHolder b.holder) (f : FitBench b) (e : (asking v).run b = .ok (r, t)) : FitBench t := by
  obtain ⟨st, es⟩ := stock_of f
  obtain ⟨A, h, m⟩ := b
  cases es
  obtain ⟨_, -, -, q⟩ := spec_imp_exists ((audits_holds aes hX h A st v hh f).2.2.2.2 _ e)
  exact q.2.1
theorem killed_ends (b : Bench) : Ends killed b fun _ => Calmed aes b := fun r t e => by
  have near : Near b t ∧ t.holder = b.holder ∧ (r = .ok () → FitBench b → FitBench t) := by
    refine (?_ : Ends killed b fun r t => Near b t ∧ t.holder = b.holder ∧ (r = .ok () → FitBench b → FitBench t)) r t e
    have a (e : Abort) : Near b b ∧ b.holder = b.holder ∧ (Except.error e = .ok () → FitBench b → FitBench b) := ⟨.refl b, rfl, fun _ => id⟩
    unfold killed
    refine .get ?_
    split
    · extract_lets src dead
      have d (r aid) : Near b (dead r aid) ∧ (dead r aid).holder = b.holder ∧ (FitBench b → FitBench (dead r aid)) := by
        have z : ∀ y, heldNonce (dead r aid).work y = none := fun y => by simp [dead, heldNonce, toVec_le]
        exact ⟨⟨rfl, rfl, fun ⟨_, _, e⟩ => nomatch e⟩, rfl, fun f => ⟨f.shelf, ⟨f.source.1, by simp [Recalls, z, f.source.1.body.1, dead, toVec_le]⟩,
          ⟨.inl (toVec_le (by simp)), by simp [z]⟩, by simp [dead, toVec_le], f.audited, trivial⟩⟩
      refine .inside a fun _ _ => .ite (fun _ => .set ⟨(d ..).1, (d ..).2.1, fun _ => (d ..).2.2⟩) fun _ => .inside a fun _ _ => .inside a fun _ _ =>
        .inside a fun x _ => ?_
      split
      · exact .set ⟨(d ..).1, (d ..).2.1, fun _ => (d ..).2.2⟩
      · exact .becomes (.throw ⟨⟨rfl, rfl, fun ⟨_, _, e⟩ => nomatch e⟩, rfl, nofun⟩)
    · exact .pure ⟨.refl b, rfl, fun _ => id⟩
  refine ⟨near.1, fun hX hh f => ?_, by rw [near.2.1]⟩
  cases r with
  | ok => exact near.2.2 rfl f
  | error z => exact asking_fit (v := sliceOf (Script.vec [])) (r := .error z) hX hh f (by rw [asking, acts_bind, e]; exact bind_tc_ok ..)
theorem accounting_ends (v) (b : Bench) : Ends (accounting aes v) b fun _ => Calmed aes b := by
  unfold accounting
  refine .get (.test (fun _ => .refl b) fun _ => ?_)
  extract_lets rest
  have hr (y t) (q : Calmed aes b t) : Ends (rest y) t fun _ => Calmed aes b := .get (.inside (fun _ => q) fun _ _ _ _ u => by
    obtain ⟨z, a, c⟩ := map_ok u
    cases c
    refine ⟨q.1, fun hX hh f => ?_, by rw [own_holder a, q.2.2]⟩
    have f := bench_holder (q.2.1 hX hh f) z.2.signer z.2.crew
    rw [← own_holder a] at f
    exact flags f _ _ _)
  exact .ite (fun _ => .keep (killed_ends b) (fun _ _ => id) hr) fun _ => hr () _ (.refl b)
theorem asking_ends (v) (b : Bench) : Ends (asking v) b fun _ => Calmed aes b := fun r t e => by
  have : Ends (asking v) b fun _ t => Near b t ∧ t.holder = { b.holder with signer := t.holder.signer, crew := t.holder.crew } := by
    unfold asking
    refine .keep (killed_ends (aes := aes) b) (fun _ _ q => ⟨q.1, q.2.2⟩) fun _ w q => .get (.test (fun _ => ⟨q.1, q.2.2⟩) fun _ => ?_)
    split
    · intro _ _ u
      obtain ⟨z, -, c⟩ := map_ok u
      cases c
      exact ⟨⟨q.1.1, q.1.2.1, fun ⟨_, _, e⟩ => nomatch e⟩, by rw [q.2.2]⟩
    · exact .throw ⟨q.1, q.2.2⟩
  exact ⟨(this r t e).1, fun hX hh f => asking_fit hX hh f e, (this r t e).2⟩
theorem takes_fit {v} {b t : Bench} {r} (hX : Sound aes) (hh : FitHolder b.holder) (f : FitBench b) (e : (takes v).run b = .ok (r, t)) : FitBench t := by
  by_cases c : v.length ≤ Usize.max
  · obtain ⟨st, es⟩ := stock_of f
    obtain ⟨A, h, m⟩ := b
    cases es
    obtain ⟨_, -, -, q⟩ := spec_imp_exists ((audits_holds aes hX h A st (sliceOf (bytesOf v)) hh f).2.2.1 _ (by rwa [sliceOf_val, bytes_bytesOf c]))
    exact q.2.1
  · have := f.source.1.body.1.1
    have := @usize_big
    exact (show Ends (takes v) b fun _ u => u = b from .get (.test (fun _ => rfl) fun _ => .test (fun _ => rfl) fun q => by omega)) r t e ▸ f
theorem stepped_fit {v} {b t : Bench} {r} (hX : Sound aes) (hh : FitHolder b.holder) (f : FitBench b) (e : (stepped aes v).run b = .ok (r, t)) :
    FitBench t ∧ t.holder = { b.holder with signer := t.holder.signer, crew := t.holder.crew } := by
  obtain ⟨st, es⟩ := stock_of f
  obtain ⟨A, h, m⟩ := b
  cases es
  obtain ⟨_, -, -, q⟩ := spec_imp_exists ((((prepares_holds aes hX).2 h hh).2 A st f).2 v _ e)
  exact q.2.2.2

end Refine.FrazilRobust.Proof.Fits
