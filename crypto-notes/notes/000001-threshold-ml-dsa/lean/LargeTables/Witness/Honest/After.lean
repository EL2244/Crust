import LargeTables.Witness.Honest.Many
import LargeTables.Witness.Honest.Budget
import LargeTables.Proof.Many.CountsTurn
import LargeTables.Proof.Signer.Ruled.Top

/-! # The game can be won after a signature, within the counts

A coordinator with no bound on its work runs the honest protocol to a signature on one message, and then signs the empty message with a short key for t. -/
noncomputable section
namespace LargeTables.Witness.Honest
open Common Common.KeyOnly Common.Prog Finset Function Classical SeedEngine LargeTables.Setting LargeTables.Run Frame
open MoulinTables (Shares)
open MoulinTables.Run.Local (leaves_bind leaves_map leaves_map' leaves_ite)
open LargeTables.Run.Several (leaves_serve)
open MoulinCores (Valid)
open MoulinCores.Witness (steal)
open MoulinCores.Run.Honest (answered mem_aside mem_unif)
variable {p : Profile} {C C' : Finset p.Party} {N : ℕ}

/-! ## Only List signs -/
/-- The empty message is not signed. -/
def Unsigned (B : Book p) : Prop := [] ∉ B.signed
theorem step_unsigned {x : Call p} (hx : Lists (· ≠ []) (.inr x)) {B : Book p} (i : Unsigned B) : Leaves (Unsigned ·.2) (Book.step C N x B) := by
  unfold Book.step
  split
  · by_cases c : ∃ j l, x = .list j l
    · obtain ⟨j, l, rfl⟩ := c
      simp only [Book.act]
      exact leaves_ite (leaves_ite (leaves_map _ fun _ e => (List.mem_cons.1 e).elim (fun e => hx e.symm) i) i) i
    · rw [← id_map (B.act C N _ x)]
      exact leaves_map' (LargeTables.Signer.Ruled.act_still _ x (fun j l e => c ⟨j, l, e⟩) B).2 fun r h => show [] ∉ r.2.signed from h.2 ▸ i
  · split
    · exact leaves_ite i (leaves_map _ fun _ => i)
    · exact i
theorem still_unsigned {x : Call p} (hx : Lists (· ≠ []) (.inr x)) {B : Book p} (i : Unsigned B) : Unsigned (Wire.still C N B x) := by
  have := step_unsigned (C := C) (N := N) hx i
  unfold Wire.still
  split
  · rename_i r e; rw [e] at this; exact this
  · exact i
theorem fold_unsigned (l : p.Party) (items : List MoulinTables.Item) {B : Book p} (i : Unsigned B) :
    Unsigned (items.foldl (fun B y => Wire.still C N B (.hold l y)) B) := by
  induction items generalizing B with
  | nil => exact i
  | cons y t ih => exact ih (still_unsigned (x := .hold l y) trivial i)
theorem move_unsigned {R : Wire.Rings p} {X : Type} {Y : X → Type} (hashed : Bytes → Wire.With R X Y Out) (ν) {W : Wire.Desk R} (i : Unsigned W.book) {x : Wire.Move R}
    (hx : ListsOn (· ≠ []) (.inr (.move x))) : Leaves (Unsigned ·.2.book) (W.move C N hashed ν x) := by
  have booked {y : Call p} (hy : Lists (· ≠ []) (.inr y)) : Leaves (Unsigned ·.2.book) (W.booked C N hashed y) :=
    leaves_map' (leaves_serve (step_unsigned hy i) _ _) fun _ h => h
  have seq {α β : Type} {E : β → Prop} (y : Wire.With R X Y α) {f : α → Wire.With R X Y β} (h : ∀ a, Leaves E (f a)) : Leaves E (y >>= f) :=
    MoulinTables.Run.Local.leaves_seq y h
  cases x with
  | hash z => exact leaves_map _ fun _ => i
  | commit l a =>
    refine leaves_ite (seq _ fun _ => leaves_map _ fun _ => ?_) i
    show Unsigned (if _ then _ else _); split_ifs <;> exact i
  | release l n d k π =>
    simp only [Wire.Desk.move]
    cases W.book.next l n d k with
    | none => exact i
    | some o =>
      simp only [Option.elim]
      have s := still_unsigned (C := C) (N := N) (x := .release l n d k) trivial i
      generalize Wire.still C N W.book (.release l n d k) = b at s
      split_ifs
      all_goals
        refine seq _ fun ok => ?_
        by_cases h : ok
        · rw [if_pos h]
          generalize (W.mine l).send (X := X) (Y := Y) C l o.chals W.matrix 0 (.release o.view) = y
          exact leaves_map y fun _ => s
        · rw [if_neg h, Signer.Counting.leaves_pure]; dsimp only; exact i
  | «show» l n m k =>
    simp only [Wire.Desk.move]
    cases W.shown l n m with
    | none => exact i
    | some o =>
      refine seq _ fun _ => ?_
      show Unsigned (Wire.Desk.book (Prod.snd (if _ then _ else _)))
      split_ifs <;> exact i
  | late x =>
    cases x
    case plus κ l n => exact booked (y := .plus κ l n) trivial
    case list l y => exact leaves_bind (booked (y := .list l y) hx) fun r h => leaves_ite (leaves_map _ fun _ => h) h
    case number l n t =>
      exact leaves_bind (booked (y := .number l n t) trivial) fun r h => Signer.Counting.elim_of (P := Leaves _) h fun _ => leaves_map _ fun _ => h
    case take l a w => show Unsigned (Wire.Desk.book (if _ then _ else _)); split_ifs; exacts [still_unsigned (x := .take l a w) trivial i, i]
    case close | spend | restart => exact still_unsigned (by trivial) i
    all_goals exact i
variable {F : Frame p} {Q Z β : Type} {A : Q → Type} {B : Z → Type}
theorem turn_unsigned (E : Ports F Q A Z β B) (dealt M own last ν) {x : F.Turn Z} (hx : ListsIn (· ≠ []) (.inr x)) {s : F.Home} (i : Unsigned s.desk.book) :
    Leaves (Unsigned ·.2.desk.book) (turn C C' N E dealt M own last ν x s) := by
  have seq {α β : Type} {E : β → Prop} (y : F.Code Q A α) {f : α → F.Code Q A β} (h : ∀ a, Leaves E (f a)) : Leaves E (y >>= f) := MoulinTables.Run.Local.leaves_seq y h
  have list (s : F.Home) (i : Unsigned s.desk.book) (l y o₁ o₂ v) : Leaves (Unsigned ·.2.desk.book) (s.list (Q := Q) (A := A) C l y o₁ o₂ v) := seq _ fun _ => i
  cases x with
  | key => cases dealt <;> exact i
  | share => cases dealt; exacts [i, leaves_ite (seq _ fun _ => i) i]
  | matrix => exact i
  | draw l => refine leaves_map _ fun g => ?_; dsimp only; split_ifs <;> exact i
  | start l x =>
    simp only [turn]
    split
    · split_ifs
      all_goals first
        | exact i
        | exact seq _ fun _ => seq _ fun b => by show Unsigned (Wire.Desk.book (Home.desk (if _ then _ else _))); split_ifs <;> exact i
    · exact i
  | collect l n =>
    simp only [turn]
    cases s.runs l n with
    | none => exact i
    | some o =>
      refine seq _ fun r => ?_
      split
      · exact list s i ..
      · exact seq _ fun _ => list s i ..
      · exact fold_unsigned l _ i
      · exact i
  | take l a y =>
    simp only [turn]
    split
    · exact seq _ fun _ => leaves_ite i (leaves_ite i (leaves_ite (leaves_ite (list { s with seeded := True } i ..) i) (leaves_ite (list s i ..) i)))
    · exact i
  | weights g | engine z => exact leaves_map _ fun _ => i
  | move x =>
    have m (hx : ListsOn (· ≠ []) (.inr (.move x))) := leaves_map' (P := fun r : _ × F.Home => Unsigned r.2.desk.book) (f := fun r => (r.1, { s with desk := r.2 }))
      (move_unsigned (C := C) (N := N) (Frame.hashed (F := F) (A := A)) ν i hx) fun _ h => h
    cases x with
    | late y => cases y <;> first | exact m hx | exact m trivial | exact leaves_map _ fun _ => i
    | _ => exact m trivial

/-! ## The forger -/
/-- It forges only if the run gave a signature that verifies. -/
def robAfter (K : Clerk F Z β B) (dealer : Bool) (r : ℕ) (S : Finset p.Party) (msg : Bytes) (a : F.Index) : F.Player Z β B (Bytes × Sig) := do
  let x ← signWith K dealer r S msg a
  if x.2.isSome then steal (fun z => call (R := Two (fun _ => Out) (Turn.Reply (F := F) β B)) (.inl z)) x.1 else pure ([], ⟨[], 0, fun _ => false⟩)
/-- At most n calls of each kind that Deployed and ToStandard count. -/
def Within (P : F.Forger) (n : ℕ) : Prop := P.Counts ⟨n, n, n, n⟩ ∧ Player.Calls P n n n n ∧ Player.Asks P n
theorem within_of {P : F.Forger} {n : ℕ} (h : Prog.Calls (fun _ => true) P n) : Within P n :=
  have all (o) : Law.Calls o P n := (h.of_le fun _ _ => rfl).law
  ⟨⟨all _, all _, all _, few_of_calls h (by simp)⟩, ⟨all _, all _, all _, all _⟩, all _⟩
variable {X : F.Rules} {fix} (hN : p.N ≤ 256) (rounds : ∀ o P, X.program o = some P → P.depth + P.height ≤ 300)
include hN rounds
theorem after_counted (dealer r S msg a) : Prog.Calls (fun _ => true) (robAfter (mailClerk X C' fix) dealer r S msg a) (2 ^ 20) := by
  refine (calls_sign hN (ok := fun _ => True) (u := 1) rounds (fun _ _ => Bool.toNat_le _) dealer r S trivial a).bind_le (b := 4) (fun x => Calls.ite ?_ (Calls.pure ..)) (by norm_num)
  exact (Calls.digest (k := 1) (fun _ => Calls.call_one _) ..).bind_le (b := 2) (fun _ => (Calls.challengeOf (k := 1) (fun _ => Calls.call_one _) ..).bind_le (fun _ => Calls.pure _ 0) le_rfl) le_rfl
theorem path_unsigned {τ : Type} {w : (z : F.setting.Call) → τ → PMF (Call.Ans _ z × τ)} {H g k key ν u} (dealer r S) {msg : Bytes} (ne : msg ≠ []) (a) :
    ∀ z ∈ (lawWith (stepOn H g k C' N F.mailPorts w dealer key ν) (signWith (mailClerk X C' fix) dealer r S msg a) ({}, u)).support, Unsigned z.2.1.desk.book := fun z hz => by
  obtain ⟨_, -, fresh⟩ := lawWith_inv_calls (o := fun x => decide (¬ ListsIn (· ≠ []) x)) (Inv := fun n (s : F.Home × τ) => n = 0 ∧ Unsigned s.1.desk.book)
    (h := stepOn H g k C' N F.mailPorts w dealer key ν) (fun x s n le ⟨e, i⟩ r hr => ⟨by omega, by
      have hx : ListsIn (· ≠ []) x := by subst e; simpa using le
      rcases x with x | x
      · rw [step_hash] at hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact i
      · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        exact lawWith_leaves (MoulinTables.Run.Local.leaves_via (turn_unsigned _ _ _ _ _ _ hx i) _) _ v hv⟩)
    (calls_sign hN (C' := C') (fix := fix) (ok := (· ≠ [])) (u := 0) rounds (fun x hx => by simp [hx]) dealer r S ne _).law (s := ({}, u)) ⟨rfl, List.not_mem_nil⟩ z hz
  exact fresh
theorem won_after {ν : Shares → PMF Pair} {S : Finset p.Party} {r : ℕ} (dealer : Bool) {msg : Bytes} (ne : msg ≠ []) (h : 1 < F.most) (J : Setup F X ∅ C') (z : F.Sized)
    (m : Mended X fix) (gives : Gives ν) (hS : #S = p.T) (hQ : 1 ≤ N) (rk : p.rank = Moulin.ranked) (hr : MoulinTables.digitError r p.T₂ ≤ 40000) :
    0 < onMessages ∅ C' N X dealer ν (robAfter (mailClerk X C' fix) dealer r S msg ⟨0, by omega⟩) := by
  obtain ⟨τ, w, u, H, g, k, key, hk, ⟨f, -⟩, pos, z, hz, e, y, hy, -, -, stored, -, -⟩ := sign_path (N := N) partReal partKey partSign dealer msg h J z m gives hS hQ rk hr
  have fresh := path_unsigned hN rounds dealer r S ne _ z hz
  refine pos _ z.2.2 (mem_aside (g := H) (fun _ => mem_unif _) _ ?_)
  rw [play, via_bind, mem_lawWith_seq]
  refine ⟨_, mem_runs (g := g) (k := k) hk (r := (([], stolen H key.pub), z.2)) (mem_lawWith_seq.2 ⟨z, hz, ?_⟩), ?_⟩
  · rw [Option.mem_def.1 hy, e, if_pos (by simp)]; exact steal_point (fun y => step_hash y _) _
  have v := stolen_valid H f
  simp only [Valid, accepts, verify_fixed, pure_bind] at v
  simp only [stored, via_bind, via_accepts', via_call, answered, accepts, verify_fixed, pure_bind, via_pure]
  exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true (.inr ⟨of_eq_true (Prog.ret.inj v), fresh⟩)).symm)

/-! ## The same in one of many runs -/
section Many
variable {n : ℕ} {τ : Type} {h : (z : Q) → τ → PMF (A z × τ)} {E : Ports F Q A Z β B} {ν H g k key} {i : Fin n}
omit hN rounds
variable (C' N E ν h H g k key i) in
/-- Each path adds at most c salts at each holder. If it adds c, it is a path in run i. -/
def Adds {α : Type} (m : F.Player Z β B α) (c : ℕ) : Prop := ∀ s u, ∀ z ∈ (lawWith (stepOn H g k C' N E h false key ν) m (s, u)).support,
  (∀ j, z.2.1.salts j ≤ s.salts j + c) ∧ ((∀ j, z.2.1.salts j = s.salts j + c) → ∀ S, Mirrors i s S →
    ∃ S', (z.1, S', z.2.2) ∈ (lawWith (manyOn C' N E ν h H g k key i) m (S, u)).support ∧ Mirrors i z.2.1 S')
theorem Lifts.adds {α : Type} {m : F.Player Z β B α} (a : Lifts C' N E ν h H g k key i m) : Adds C' N h E ν H g k key i m 0 :=
  fun s u z hz => ⟨fun j => (congrFun (a s u z hz).1 j).le, fun _ => (a s u z hz).2⟩
theorem Adds.bind {α γ : Type} {x : F.Player Z β B α} {f : α → F.Player Z β B γ} {c d : ℕ} (a : Adds C' N h E ν H g k key i x c)
    (b : ∀ y, Adds C' N h E ν H g k key i (f y) d) : Adds C' N h E ν H g k key i (x >>= f) (c + d) := fun s u z hz => by
  obtain ⟨y, hy, hz⟩ := mem_lawWith_seq.1 hz
  obtain ⟨a₁, a₂⟩ := a s u y hy
  obtain ⟨b₁, b₂⟩ := b y.1 y.2.1 y.2.2 z hz
  refine ⟨fun j => by have := a₁ j; have := b₁ j; omega, fun e S m => ?_⟩
  obtain ⟨S₁, p₁, m⟩ := a₂ (fun j => by have := a₁ j; have := b₁ j; have := e j; omega) S m
  obtain ⟨S₂, p₂, m⟩ := b₂ (fun j => by have := a₁ j; have := b₁ j; have := e j; omega) S₁ m
  exact ⟨S₂, mem_lawWith_seq.2 ⟨_, p₁, p₂⟩, m⟩
theorem many_hash (z : Bytes) (S) : manyOn C' N E ν h H g k key i (.inl z) S = .pure (H z, S) := by simp only [manyOn, under, lawWith_pure, PMF.pure_map]
theorem lifts_moves {α : Type} (m : Wire.Player F.rings α) : Lifts C' N E ν h H g k key i (m.via (movedOn β B)) := by
  induction m with
  | ret a => exact lifts_pure a
  | draw q f ih =>
    intro s u z hz
    obtain ⟨b, hb, hz⟩ := (PMF.mem_support_bind_iff ..).1 hz
    exact ⟨(ih b s u z hz).1, fun S m => ((ih b s u z hz).2 S m).imp fun _ c => ⟨(PMF.mem_support_bind_iff ..).2 ⟨b, hb, c.1⟩, c.2⟩⟩
  | ask x f ih =>
    refine lifts_bind ?_ ih
    rcases x with x | _ | _ | _ | _ | x
    · intro s u z hz
      rw [movedOn, lawWith_call, step_hash] at hz
      obtain rfl := (PMF.mem_support_pure_iff ..).1 hz
      exact ⟨rfl, fun S m => ⟨S, by rw [movedOn, lawWith_call, many_hash]; exact (PMF.mem_support_pure_iff ..).2 rfl, m⟩⟩
    iterate 4 exact lifts_pure _
    exact lifts_turn (x := .move x) trivial nofun
theorem adds_sign (K : Clerk F Z β B) (r S msg a) : Adds C' N h E ν H g k key i (signWith K false r S msg a) 4 := by
  have batch (o m) : Adds C' N h E ν H g k key i (batchOn K o m) 1 := fun s u z hz => batch_many K o m hz
  have map {α γ : Type} {x : F.Player Z β B α} {f : α → γ} {c : ℕ} (a : Adds C' N h E ν H g k key i x c) : Adds C' N h E ν H g k key i (f <$> x) (c + 0) := by
    rw [map_eq_pure_bind]; exact a.bind fun _ => (lifts_pure _).adds
  have keyed : Adds C' N h E ν H g k key i (keyOn K) (1 + (0 + (1 + 0))) := (batch _ _).bind fun _ => (lifts_list _).adds.bind fun _ => (batch _ _).bind fun _ =>
    (lifts_bind (lifts_list _) fun _ => lifts_bind (lifts_turn (x := .matrix) trivial nofun) fun _ => lifts_bind (lifts_list _) fun _ =>
      lifts_bind (lifts_list _) fun _ => lifts_pure _).adds
  exact (lifts_engine _).adds.bind fun _ => (map keyed).bind fun _ => map ((batch _ _).bind fun _ => (batch _ _).bind fun _ => (lifts_moves _).adds)
end Many
theorem won_after_many {ν : Shares → PMF Pair} {S : Finset p.Party} {r : ℕ} {msg : Bytes} (ne : msg ≠ []) (h : 1 < F.most) (J : Setup F X ∅ C') (z : F.Sized)
    (m : Mended X fix) (gives : Gives ν) (hS : #S = p.T) (hQ : 1 ≤ N) (rk : p.rank = Moulin.ranked) (hr : MoulinTables.digitError r p.T₂ ≤ 40000) {n : ℕ} (i : Fin n) :
    0 < allOnMessages ∅ C' N X ν ((i, ·) <$> inRun i (robAfter (mailClerk X C' fix) false r S msg ⟨0, by omega⟩)) := by
  obtain ⟨τ, w, u, H, g, k, key, -, ⟨f, -⟩, pos, z, hz, e, y, hy, -, -, stored, -, four⟩ := sign_path (N := N) partReal partKey partSign false msg h J z m gives hS hQ rk hr
  have fresh := path_unsigned hN rounds false r S ne _ z hz
  obtain ⟨S₁, p₁, m₁⟩ := (adds_sign (i := i) _ r S msg _ _ _ z hz).2 (fun j => (four j).1) {} ⟨rfl, nofun⟩
  have path : (([], stolen H key.pub), S₁, z.2.2) ∈ (lawWith (manyOn C' N F.mailPorts ν w H g k key i)
      (robAfter (mailClerk X C' fix) false r S msg ⟨0, by omega⟩) ({}, u)).support :=
    mem_lawWith_seq.2 ⟨_, p₁, by rw [Option.mem_def.1 hy, e, if_pos (by simp)]; exact steal_point (fun y => many_hash y _) _⟩
  refine pos _ z.2.2 (mem_aside (g := H) (fun _ => mem_unif _) _ ?_)
  rw [playAll, via_bind, via_sample, lawWith_sample_seq, PMF.mem_support_bind_iff]
  refine ⟨fun _ => key.1.2, mem_unif _, ?_⟩
  rw [via_bind, mem_lawWith_seq]
  refine ⟨(((i, [], stolen H key.pub), S₁), z.2.2), ?_, ?_⟩
  · rw [lawWith_via]
    refine mem_aside (g := tagged g k) (fun y => by cases y; exacts [table_full (k := k) _, wire_full (g := g) _]) _ ?_
    rw [← lawWith_via, via_serve, via_serve, lawWith_serve, PMF.mem_support_map_iff]
    refine ⟨((i, [], stolen H key.pub), S₁, z.2.2), mem_lawWith_map.2 ⟨(([], stolen H key.pub), S₁, z.2.2), ?_, rfl⟩, rfl⟩
    rw [inRun, lawWith_via]
    convert path using 3
    funext y s
    cases y
    · simp only [lawWith_call, manyOn, under, via_map, via_call, answered, map_pure]
    · simp only [lawWith_call]; rfl
  have v := stolen_valid H f
  have d : (S₁.home i).desk = z.2.1.desk := by rw [← m₁.1]
  simp only [Valid, accepts, verify_fixed, pure_bind] at v
  simp only [d, stored, Option.elim_some, via_bind, via_accepts', via_call, answered, accepts, verify_fixed, pure_bind, via_pure]
  exact mem_lawWith_pure.2 (congrArg (·, _) (eq_true (.inl ⟨of_eq_true (Prog.ret.inj v), fresh⟩)).symm)
omit hN rounds
/-- **At each row of the specification the games of ToStandard and AllToStandard can be won after a signature,** by a forger with at most 2^20 calls of each
kind, far under the caps at a largest batch of 576. So the games sign, they count a forgery on a new message after this, and the counts admit a run with key generation, batches,
Commit and one list of one position. -/
theorem won_after_signing (z : Size) (hz : z ∈ rows) (chain : Bool) : ∃ (p : Profile) (F : Frame p) (X : F.Rules) (d : Chains) (fix : _) (h : 1 < F.most),
    p.chain = chain ∧ AtSize z F X d ∧ ∀ C' S : Finset p.Party, #C' = z.f → #S = z.T → ∀ msg, msg ≠ [] →
      let P (dealer : Bool) : F.Forger := robAfter (mailClerk X C' fix) dealer z.r S msg ⟨0, by omega⟩
      (∀ dealer, Within (P dealer) (2 ^ 20) ∧ 0 < onMessages ∅ C' 1 X dealer (drawn d) (P dealer)) ∧ ∀ n (i : Fin n), let P' : F.Forgers n := (i, ·) <$> inRun i (P false)
        P'.Counts ⟨2 ^ 20, 2 ^ 20, 2 ^ 20, 2 ^ 20⟩ ∧ P'.plain.Calls (2 ^ 20) (2 ^ 20) (2 ^ 20) (2 ^ 20) ∧ P'.plain.Asks (2 ^ 20) ∧ 0 < allOnMessages ∅ C' 1 X (drawn d) P' := by
  obtain ⟨p, F, X, d, c, h⟩ := deployable z hz chain
  have ex (o : F.Order) : ∃ fix : F.Dg → (p.Party → F.Listed) →+ p.Party → F.setting.Drafts, ∀ P, X.program o = some P → P.Corrects fun g => fix g := by
    rcases e : X.program o with _ | P
    · exact ⟨0, nofun⟩
    · obtain ⟨fix, m⟩ := (h.pairs.2.choose_spec.2 o P e).2.2.2
      exact ⟨fix, fun _ x => Option.some.inj x ▸ m⟩
  choose fix m using ex
  have most : 1 < F.most := lt_of_lt_of_eq (by norm_num) h.slots.2.2.2.symm
  refine ⟨p, F, X, d, fix, most, c, h, fun C' S hC hS msg ne => ?_⟩
  have J := h.setup ∅ C' (empty_subset _) (hC.trans h.holders.2.1.symm)
  have gives := chains_give J.profile h.noise.1 h.noise.2
  have all (dealer) := after_counted (C' := C') (fix := fix) J.profile.sizes.1 h.rounds dealer z.r S msg ⟨0, by omega⟩
  refine ⟨fun dealer => ⟨within_of (all dealer), won_after J.profile.sizes.1 h.rounds dealer ne most J h.sized m gives (hS.trans h.holders.2.2.symm) le_rfl
    h.pick.1 h.pick.2⟩, fun n i => ?_⟩
  intro P'
  have one : Prog.Calls (fun _ => true) P' (1 * 2 ^ 20) := Calls.map (Calls.via (o := fun _ => true) (by rintro (_ | _) <;> exact Calls.call_one _) (all false))
  have two : Prog.Calls (fun _ => true) P'.plain (1 * (1 * 2 ^ 20)) := Calls.via (o := fun _ => true) (by rintro (_ | _) <;> exact Calls.call_one _) one
  have three (o) : Law.Calls o P'.plain (2 ^ 20) := (two.of_le fun _ _ => rfl).law
  exact ⟨(within_of two.map).1, ⟨three _, three _, three _, three _⟩, three _, won_after_many J.profile.sizes.1 h.rounds ne most J h.sized m gives (hS.trans h.holders.2.2.symm) le_rfl h.pick.1 h.pick.2 i⟩

end LargeTables.Witness.Honest
