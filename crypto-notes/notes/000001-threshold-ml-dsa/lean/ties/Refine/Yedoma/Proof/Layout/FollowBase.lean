import Refine.Yedoma.Statement.Layout
import Refine.Yedoma.Proof.Basics
import Refine.Yedoma.Proof.Sets
import Refine.Yedoma.Proof.Profile
/-! # The calls on the program, in the form that the layout takes -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Refine.SeedEngine (Words64)
open Builder (on Makes)
open Deal (IsDealing Dealing)

/-- The claims of the other parts. -/
structure Deps : Prop where
  (h64 : Words64) (builder : BuilderFollows) (deal : Deal.DealBuilds) (lanes : Deal.OnLanes) (pieces : Pieces.PiecesFollow)
  (lines : LinesFollow) (sort : SortFollows) (orders : OnOrders)

theorem big : 2 ^ 24 ≤ Usize.max := by have := lanes_le; simpa [lanes] using this
theorem late_le (h : Words64) : late ≤ Usize.max := by have := h; unfold Words64 at this; simp [late]; scalar_tac

/-- v is o with its first k entries replaced by some whose readings are ys. -/
def Upto {α β : Type} (f : α → β) (o : List α) (k : ℕ) (v : List α) (ys : List β) : Prop :=
  ∃ a, v = a ++ o.drop k ∧ a.length = k ∧ a.map f = ys
section
variable {α β : Type} {f : α → β} {o v : List α} {k : ℕ} {ys : List β}
theorem Upto.start : Upto f o 0 o [] := ⟨[], by simp, rfl, rfl⟩
theorem Upto.length (h : Upto f o k v ys) (hk : k ≤ o.length) : v.length = o.length := by
  obtain ⟨a, rfl, h, -⟩ := h; simp; omega
theorem Upto.get (h : Upto f o k v ys) (hk : k < o.length) (hv : k < v.length) : v[k] = o[k] := by
  obtain ⟨a, rfl, rfl, -⟩ := h; simp
theorem Upto.set (h : Upto f o k v ys) (hk : k < o.length) (x : α) : Upto f o (k + 1) (v.set k x) (ys ++ [f x]) := by
  obtain ⟨a, rfl, rfl, rfl⟩ := h
  exact ⟨a ++ [x], by rw [List.drop_eq_getElem_cons hk, List.set_append_right _ _ le_rfl]; simp [-List.getElem_cons_drop], by simp, by simp⟩
theorem Upto.keep (h : Upto f o k v ys) (hk : k < o.length) : Upto f o (k + 1) v (ys ++ [f o[k]]) := by
  have hv : k < v.length := by rw [h.length hk.le]; exact hk
  have := h.set hk v[k]
  rwa [List.set_getElem_self, h.get hk hv] at this
theorem Upto.done (h : Upto f o k v ys) (hk : k = o.length) : v.map f = ys := by
  obtain ⟨a, rfl, -, rfl⟩ := h; simp [hk]
end

variable [X : Engine] {c : gates.Builder} {b : Builder} {α : Type}
theorem on_run {x : Build.Makes α} {a} (run : on x (.of c) = some (a, b)) :
    ∃ p, x c.program = some (a, p) ∧ Builder.of { c with program := p } = b := by
  obtain ⟨⟨a', p⟩, e, e'⟩ := Option.map_eq_some_iff.1 run
  cases e'; exact ⟨p, e, rfl⟩
theorem answers_run {σ : Type} {fits : Prop} {f : σ → Result (α × σ)} {s r} (run : answers fits f s = some r) : fits ∧ f s = ok r := by
  unfold answers at run; split at run
  · exact ⟨‹_›, returns_eq_some.1 run⟩
  · cases run
theorem changes_run {σ : Type} {fits : Prop} {f : σ → Result σ} {s u r} (run : changes fits f s = some (u, r)) : fits ∧ f s = ok r := by
  unfold changes at run; split at run
  · obtain ⟨a, e, e'⟩ := Option.map_eq_some_iff.1 run
    cases e'; exact ⟨‹_›, returns_eq_some.1 e⟩
  · cases run
/-- The result of a call on the program. -/
abbrev Did (c : gates.Builder) (a : α) (b : Builder) (r : α × X.Program) : Prop := r.1 = a ∧ Builder.of { c with program := r.2 } = b
theorem answered {fits : Prop} {f : X.Program → Result (α × X.Program)} {a} (run : on (answers fits f) (.of c) = some (a, b)) {call}
    (e : f c.program = call) : call ⦃ Did c a b ⦄ := by
  obtain ⟨p, r, e'⟩ := on_run run
  exact spec_of_eq (e ▸ (answers_run r).2) ⟨rfl, e'⟩
theorem changed {fits : Prop} {f : X.Program → Result X.Program} {a} (run : on (changes fits f) (.of c) = some (a, b)) {call}
    (e : f c.program = call) : call ⦃ p => Builder.of { c with program := p } = b ⦄ := by
  obtain ⟨p, r, e'⟩ := on_run run
  exact spec_of_eq (e ▸ (changes_run r).2) e'
theorem word_eq {n : Usize} {N : ℕ} (e : n.val = N) : word N = n := by subst e; simp
theorem slice_eq {α : Type} {s : Slice α} {l : List α} (e : s.val = l) : slice l = s := by subst e; simp

open yedoma.seed_engine.program
theorem pick_f {L u a} (run : on (Build.pick L u) (.of c) = some (a, b)) {s : Slice Wire} (e : s.val = L) :
    Program.pick c.program s u ⦃ Did c a b ⦄ := answered run (by rw [slice_eq e]; rfl)
theorem picks_f {N R a} (run : on (Build.picks N R) (.of c) = some (a, b)) {n r : Usize} (en : n.val = N) (er : r.val = R) :
    Program.picks c.program n r ⦃ Did c a b ⦄ := answered run (by rw [word_eq en, word_eq er]; rfl)
theorem given_public_f {N R a} (run : on (Build.givenPublic N R) (.of c) = some (a, b)) {n r : Usize} (en : n.val = N) (er : r.val = R) :
    Program.given_public c.program n r ⦃ Did c a b ⦄ := answered run (by rw [word_eq en, word_eq er]; rfl)
theorem given_f {ring N R a} (run : on (Build.given ring N R) (.of c) = some (a, b)) {n r : Usize} (en : n.val = N) (er : r.val = R) :
    Program.given c.program ring n r 0#u32 ⦃ Did c a b ⦄ := answered run (by rw [word_eq en, word_eq er]; rfl)
theorem source_f {family ring N a} (run : on (Build.source family ring N) (.of c) = some (a, b)) {n : Usize} (en : n.val = N) :
    Program.source c.program family ring n ⦃ Did c a b ⦄ := answered run (by rw [word_eq en]; rfl)
theorem sum_f {U N R a} (run : on (Build.sum U N R) (.of c) = some (a, b)) {n r : Usize} (en : n.val = N) (er : r.val = R) :
    Program.sum c.program U n r ⦃ Did c a b ⦄ := answered run (by rw [word_eq en, word_eq er]; rfl)
theorem tie_f {w a} (run : on (Build.tie w) (.of c) = some (a, b)) : Program.tie c.program w ⦃ Did c a b ⦄ := answered run rfl
theorem keep_f {l z U a} (run : on (Build.keep l z U) (.of c) = some (a, b)) :
    Program.keep c.program (form l z) U 0#usize ⦃ Did c a b ⦄ := answered run rfl
theorem output_f {w a} (run : on (Build.output w) (.of c) = some (a, b)) :
    Program.output c.program w ⦃ p => Builder.of { c with program := p } = b ⦄ := changed run rfl
theorem numbers_f {J L t a} (run : on (Build.numbers J L t) (.of c) = some (a, b)) {j : Usize} {s : Slice (Wire × U32)} (ej : j.val = J)
    (e : s.val = L.zipIdx.map fun x => (x.1, word32 (2 ^ x.2))) :
    Program.numbers c.program j s (.Direct t 1#u32) ⦃ p => Builder.of { c with program := p } = b ⦄ :=
  changed run (by rw [word_eq ej, slice_eq e]; rfl)
theorem run_get {σ : Type} {s : σ} {r} : (get : Does σ σ) s = some r ↔ r = (s, s) := by
  show some (s, s) = some r ↔ _
  simp [eq_comm]
theorem run_modify {σ : Type} {s : σ} {f : σ → σ} {r} : (modify f : Does σ PUnit) s = some r ↔ r = ((), f s) := by
  show some ((), f s) = some r ↔ _
  simp [eq_comm]

abbrev Inst := gates.Builder.Insts.YedomaGatesGatesWirePublic
variable (H : Deps)
include H
theorem tracks : Tracks Inst Builder.gates IsBuilder := (H.builder H.h64).1
theorem turn_f {S u} (run : Builder.turnTo S (.of c) = some (u, b)) {s : Usize} (e : s.val = S) :
    gates.Builder.turn_to c s ⦃ c' => Builder.of c' = b ⦄ := by
  subst e; exact ((H.builder H.h64).2.2 c).2.1 s b run
theorem fixed_f {L a} (run : Builder.fixed L (.of c) = some (a, b)) {l : alloc.vec.Vec U32} (e : nats l.val = L) :
    gates.Builder.fixed c l ⦃ r c' => r = a ∧ Builder.of c' = b ⦄ := by
  subst e; exact ((H.builder H.h64).2.2 c).2.2 l a b run
theorem open_f {w R a} (run : Builder.open w R (.of c) = some (a, b)) {r : Usize} (e : r.val = R) :
    gates.Builder.Insts.YedomaGatesGatesWirePublic.open c w r ⦃ x c' => x = a ∧ Builder.of c' = b ⦄ := by
  subst e; exact (tracks H).open c _ w r rfl a b run
theorem latest_f {L a} (run : Pieces.latest L (.of c) = some (a, b)) {l : Slice Public} (e : l.val = L) :
    layout.latest c l ⦃ r => r.val = a ∧ a < late ∧ Builder.of c = b ⦄ := by
  subst e; exact spec_mono ((H.pieces H.h64).1 c l _ run) fun _ h => ⟨h.1, h.2.1, h.2.2.symm⟩
theorem words_f {d D} (hd : IsDealing d D) {l : deal.Lines} {L a} (run : D.words L (.of c) = some (a, b)) (e : Deal.Lines.of l = L) :
    deal.Dealing.words d c l ⦃ r c' => columnsOf r.val = a ∧ Builder.of c' = b ∧ ∀ x ∈ r.val, x.val.length ≤ 32 ⦄ := by
  subst e
  refine spec_mono ((H.deal H.h64 d D hd c).2.2 l a b run) ?_
  rintro ⟨r, c'⟩ ⟨h1, h2⟩
  refine ⟨h1, h2, fun x hx => ?_⟩
  have : ∀ y ∈ a, y.length ≤ 32 := by
    rw [Deal.Dealing.words, mapM_as_fold] at run
    refine foldlM_keeps (fun _ y _ => ∀ z ∈ y, z.length ≤ 32) run (by simp) fun i h y s z t hp e w hw => ?_
    obtain ⟨m, _, r', e⟩ := run_map.1 e
    cases e
    rcases List.mem_append.1 hw with h | h
    · exact hp w h
    · have := mapM_length r'
      simp only [List.mem_singleton] at h
      subst h; rw [this]; simp [Deal.width]; split <;> omega
  exact this _ (h1 ▸ List.mem_map_of_mem hx)
theorem lines_f {d D} (hd : IsDealing d D) {S long P late a} (run : D.lines S long P late (.of c) = some (a, b)) {s : Usize}
    {pools : Slice deal.Pool} (es : s.val = S) (e : pools.val.map .of = P) (hl : P.length < lanes) :
    deal.Dealing.lines d c s long pools late ⦃ l d' c' => Deal.Lines.of l = a.1 ∧ IsDealing d' a.2 ∧ Builder.of c' = b ⦄ := by
  subst es e; exact (H.deal H.h64 d D hd c).1 s long pools late (by simpa using hl) a b run
omit X H in
theorem dv {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
omit X H in
theorem ite_bind {σ β γ : Type} {q : Prop} [Decidable q] {x y : Does σ β} {f : β → Does σ γ} {s r}
    (h : (if q then x >>= f else y >>= f) s = some r) : ((if q then x else y) >>= f) s = some r := by split <;> simp_all
open gates.Builder.Insts.YedomaGatesGatesWirePublic in
theorem and_f {w u a} (run : on (Build.and w u) (.of c) = some (a, b)) : and c w u ⦃ x c' => x = a ∧ Builder.of c' = b ⦄ :=
  (tracks H).and c _ w u rfl a b run
open gates.Builder.Insts.YedomaGatesGatesWirePublic in
theorem xor_f {w u a} (run : on (Build.xor w u) (.of c) = some (a, b)) : xor c w u ⦃ x c' => x = a ∧ Builder.of c' = b ⦄ :=
  (tracks H).xor c _ w u rfl a b run
open gates.Builder.Insts.YedomaGatesGatesWirePublic in
theorem not_f {w a} (run : on (Build.not w) (.of c) = some (a, b)) : not c w ⦃ x c' => x = a ∧ Builder.of c' = b ⦄ :=
  (tracks H).not c _ w rfl a b run
open gates.Builder.Insts.YedomaGatesGatesWirePublic in
theorem zeros_f {N a} (run : on (Build.zeros N) (.of c) = some (a, b)) {n : Usize} (e : n.val = N) :
    zeros c n ⦃ x c' => x = a ∧ Builder.of c' = b ⦄ := by subst e; exact (tracks H).zeros c _ n rfl a b run
open gates.Builder.Insts.YedomaGatesGatesWirePublic in
theorem concat_f {L a} (run : on (Build.concat L) (.of c) = some (a, b)) {l : Slice (Wire × Usize × Usize)} (e : runs l.val = L) :
    concat c l ⦃ x c' => x = a ∧ Builder.of c' = b ⦄ := by subst e; exact (tracks H).concat c _ l rfl a b run
theorem sort_f {kind w L a} {n : Usize} (run : Builder.gates.sort kind n.val w L (.of c) = some (a, b)) {l : Slice Wire} (e : l.val = L)
    (h1 : 0 < n.val) (h2 : n.val ≤ 64) (h3 : L.length = payloadSize kind) : sort.sort Inst c kind n w l ⦃ x c' =>
      a = ⟨x.place.val, x.payload.val, x.live, x.lambda⟩ ∧ Builder.of c' = b ⦄ := by
  subst e; exact (H.sort _ _ _ _ _ _ _ (tracks H) c _ rfl).1 kind n w l h1 h2 h3 a b run
theorem tables_f {w L a} (run : Builder.gates.tables L w (.of c) = some (a, b)) {l : Slice Wire} (e : l.val = L) (h : L.length = 11) :
    sort.tables Inst c l w ⦃ x c' => x.1.val = a.1 ∧ x.2.val = a.2 ∧ Builder.of c' = b ⦄ := by
  subst e
  exact spec_mono ((H.sort _ _ _ _ _ _ _ (tracks H) c _ rfl).2 l w h a b run) fun ⟨_, _⟩ h => ⟨h.1.1, h.1.2, h.2⟩
theorem code_f {p : profile.Profile} (hp : (Profile.of p).Valid) : profile.Profile.code p ⦃ r => IsCode r (Profile.of p).codeOf ⦄ :=
  spec_mono (code_spec p hp) fun _ h => by first | exact h | exact h.1
theorem flag_f {L a} (run : Builder.gates.flag L (.of c) = some (a, b)) {l : Slice Wire} (e : l.val = L) :
    lines.flag Inst c l ⦃ r c' => (r.1, r.2.val) = a ∧ Builder.of c' = b ⦄ := by
  subst e
  exact spec_mono ((H.lines _ _ _ _ _ _ _ (tracks H) c _ rfl).1 l _ _ run) fun ⟨_, _⟩ h => ⟨Prod.ext h.1.1 h.1.2, h.2⟩
section
variable {code : profile.Code} {k : Code} (hc : IsCode code k) (hk : k.Known) (w : alloc.vec.Vec (alloc.vec.Vec Wire))
  (hw : ∀ x ∈ w.val, x.val.length ≤ 32)
include hc hk hw
theorem nonce_f {a} (run : Builder.gates.nonce k (columnsOf w.val) (.of c) = some (a, b)) (J) :
    lines.nonce Inst J c code w.deref ⦃ r c' => r.digits.val = a.1 ∧ r.top.val = a.2 ∧ Builder.of c' = b ⦄ :=
  spec_mono (((H.lines _ _ _ _ _ _ _ (tracks H) c _ rfl).2 code k hc hk w.deref (by rwa [dv])).1 J _ _ (by rwa [dv]))
    fun ⟨_, _⟩ h => ⟨h.1.1, h.1.2, h.2⟩
theorem rounding_f {a} (run : Builder.gates.rounding k (columnsOf w.val) (.of c) = some (a, b)) :
    lines.rounding Inst c code w.deref ⦃ r c' => r.flag = a.2.1 ∧ r.payload.val = a.2.2 ∧ Builder.of c' = b ⦄ :=
  spec_mono (((H.lines _ _ _ _ _ _ _ (tracks H) c _ rfl).2 code k hc hk w.deref (by rwa [dv])).2.1 _ _ (by rwa [dv]))
    fun ⟨_, _⟩ h => ⟨h.1.2.1, h.1.2.2, h.2⟩
theorem digit_f {a} (run : Builder.gates.digit k (columnsOf w.val) [] (.of c) = some (a, b)) {s} (e : s.val = []) :
    lines.digit Inst c code w.deref s ⦃ r c' => r.digits.val = a.1 ∧ r.top.val = a.2 ∧ Builder.of c' = b ⦄ :=
  spec_mono (((H.lines _ _ _ _ _ _ _ (tracks H) c _ rfl).2 code k hc hk w.deref (by rwa [dv])).2.2.1 s (by simp [e]) _ _ (by rwa [dv, e]))
    fun ⟨_, _⟩ h => ⟨h.1.1, h.1.2, h.2⟩
theorem mask_f {L a} (run : Builder.gates.mask k (columnsOf w.val) L (.of c) = some (a, b)) {s : Slice Wire} (e : s.val = L) :
    lines.mask Inst c code w.deref s ⦃ r c' => r.val = a ∧ Builder.of c' = b ⦄ :=
  ((H.lines _ _ _ _ _ _ _ (tracks H) c _ rfl).2 code k hc hk w.deref (by rwa [dv])).2.2.2.1 s _ _ (by rwa [dv, e])
end
omit H in
theorem pick_each_f {L u a} (run : Program.pickEach L u (.of c) = some (a, b)) {l : Slice Wire} (e : l.val = L) :
    layout.pick_each c l u ⦃ r c' => r.val = a ∧ Builder.of c' = b ⦄ := by
  subst e
  unfold layout.pick_each layout.pick_each_loop
  refine map_follows _ _ _ (fun x y t => x.2.val = y ∧ Builder.of x.1 = t) _ _ _ (by simp) run ⟨rfl, rfl⟩ ?_ ?_
  · rintro i it it' ⟨c1, out⟩ y t z u h e hy ⟨rfl, rfl⟩ r
    simp only [layout.pick_each_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at hy
    step as ⟨w, hw⟩
    step as ⟨s, hs⟩
    step with pick_f r (s := s) (by simp [hs, hw]) as ⟨w1, p, g1, g2⟩
    have := l.property
    step as ⟨o, ho⟩
    simp_all
  · rintro it it' ⟨c1, out⟩ e ⟨rfl, rfl⟩
    simp [layout.pick_each_loop.body, e]
end Refine.Yedoma.Proof.Laying
