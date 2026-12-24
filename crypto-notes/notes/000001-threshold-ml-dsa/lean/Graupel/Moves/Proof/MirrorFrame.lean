import Graupel.Moves.Proof.MirrorRel
/-! # Across resharing: what a step of one machine leaves as it is -/
noncomputable section
namespace Graupel.Reshare.Moves.Mirror
export Graupel.Falls.Mirror (go_pure go_call go_bind go_map go_ite lawWith_go go_each go_forM noDraw_forM)
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Falls Graupel.Proof
open Graupel.Reshare.Moves.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows)
variable {E : Evaluator} {L : Line} {kem : Kem} {m m' m'' : Memory E L}

/-! ## The memory -/
theorem grows_trans (g : Grows m m') (g' : Grows m' m'') : Grows m m'' :=
  ⟨fun j s y h => by
    obtain ⟨y', h', a, b, c, d, e⟩ := g.slot j s y h
    obtain ⟨y'', h'', a', b', c', d', e'⟩ := g'.slot j s y' h'
    exact ⟨y'', h'', a'.trans a, b'.trans b, c'.trans c, fun L u => d' L (d L u), fun B u => e' B (e B u)⟩,
  fun _ _ _ h => g'.bound _ _ _ (g.bound _ _ _ h), fun j B a => have u := g.tries j B a; have v := g'.tries j B a
    ⟨fun _ h => v.1 _ (u.1 _ h), fun _ h => v.2 _ (u.2 _ h), v.3 ∘ u.3, fun _ h => v.4 _ (u.4 _ h), v.5 ∘ u.5, fun _ h => v.6 _ (u.6 _ h)⟩,
  fun _ _ _ h => g'.settled _ _ _ (g.settled _ _ _ h), fun _ h => g'.opened _ (g.opened _ h), fun c => (g.book c).trans (g'.book c),
  List.Subset.trans g.tasks g'.tasks, List.Subset.trans g.listed g'.listed, List.Subset.trans g.mus g'.mus,
  List.Subset.trans g.freed g'.freed, g'.bad ∘ g.bad, g.next.trans g'.next, fun _ _ h => g'.held _ _ (g.held _ _ h)⟩
/-- The memory changes at machine i alone, as far as batches and attempts go, and nobody is corrupted. -/
structure Only (i : Seat L) (m m' : Memory E L) : Prop where
  (grows : Grows m m') (marked : ∀ c, (m'.book c).marked = (m.book c).marked) (falling : m'.falling = m.falling) (held : m'.held = m.held)
  slots : ∀ j z (y : Wide.Slot E L), (y.t.c, j) ≠ i → (m'.slot j z = some y ↔ m.slot j z = some y)
  rest : ∀ j (B : Fixed E L), (B.t.c, j) ≠ i → m'.bound j B = m.bound j B ∧ m'.tries j B = m.tries j B
theorem Only.refl (i : Seat L) (m : Memory E L) : Only i m m := ⟨.refl m, fun _ => rfl, rfl, rfl, fun _ _ _ _ => .rfl, fun _ _ _ => ⟨rfl, rfl⟩⟩
theorem Only.trans {i : Seat L} (g : Only i m m') (g' : Only i m' m'') : Only i m m'' :=
  ⟨grows_trans g.1 g'.1, fun c => (g'.2 c).trans (g.2 c), g'.3.trans g.3, g'.4.trans g.4, fun j z y n => (g'.5 j z y n).trans (g.5 j z y n),
    fun j B n => ⟨(g'.6 j B n).1.trans (g.6 j B n).1, (g'.6 j B n).2.trans (g.6 j B n).2⟩⟩
theorem Only.free {i : Seat L} (g : Only i m m') {c j} (h : m.Free c j) : m'.Free c j := ⟨g.falling.trans h.1, g.marked c ▸ h.2⟩
/-- Batches, attempts and corruptions are as they were. -/
structure Still (m m' : Memory E L) : Prop where
  (grows : Grows m m') (slot : m'.slot = m.slot) (bound : m'.bound = m.bound) (tries : m'.tries = m.tries)
  (marked : ∀ c, (m'.book c).marked = (m.book c).marked) (falling : m'.falling = m.falling) (next : m'.next = m.next) (held : m'.held = m.held)
theorem Still.refl (m : Memory E L) : Still m m := ⟨.refl m, rfl, rfl, rfl, fun _ => rfl, rfl, rfl, rfl⟩
theorem Still.trans (g : Still m m') (g' : Still m' m'') : Still m m'' := ⟨grows_trans g.1 g'.1, g'.2.trans g.2, g'.3.trans g.3,
  g'.4.trans g.4, fun c => (g'.5 c).trans (g.5 c), g'.6.trans g.6, g'.7.trans g.7, g'.8.trans g.8⟩
theorem Still.only (g : Still m m') (i) : Only i m m' :=
  ⟨g.1, g.5, g.6, g.8, fun _ _ _ _ => by rw [g.2], fun _ _ _ => by rw [g.3, g.4]; exact ⟨rfl, rfl⟩⟩
theorem Still.at' (g : Still m m') (j B a) : m'.at' j B a = m.at' j B a := by simp only [Memory.at', g.2, g.3, g.4]
theorem Still.live (g : Still m m') (j B a) : m'.live j B a = m.live j B a := by simp only [Memory.live, g.at', g.4]
theorem Still.took (g : Still m m') (j B a) : took m' j B a = took m j B a := by simp only [Mirror.took, g.4]
theorem Still.bare (g : Still m m') {i} (h : m.Bare i) : m'.Bare i :=
  ⟨fun s y e c k q => g.grows.opened _ (h.1 s y (g.slot ▸ e) c k q), fun B a u e c => g.grows.opened _ (h.2 B a u (g.at' .. ▸ e) c)⟩
theorem settled_up (g : Grows m m') {B a} (h : (m.settled B a).isSome) : (m'.settled B a).isSome :=
  let ⟨H, e⟩ := Option.isSome_iff_exists.1 h; Option.isSome_of_mem (g.settled _ _ H e)
theorem Done.mono {v v' v'' : Vault L kem} {s j y} (h : Done v v' s j y) (u : v'.log ⊆ v''.log) : Done v v'' s j y :=
  fun k e => let ⟨x, a, c⟩ := h k e; ⟨x, a, u c⟩
theorem Done.congr {v u v' : Vault L kem} {s j y} (h : Done v v' s j y) (f : u.fallen = v.fallen) (o : u.origin s = v.origin s)
    (r : (u.ring s).held = (v.ring s).held) : Done u v' s j y := by
  have : u.Hidden = v.Hidden := funext fun _ => by simp only [Vault.Hidden, f]
  simpa only [Done, Vault.label, this, o, r] using h
theorem twin_trans {v v' v'' : Vault L kem} (a : v.Twin v') (b : v.Twin v'') : v'.Twin v'' :=
  ⟨b.1.trans a.1.symm, b.2.trans a.2.symm, b.3.trans a.3.symm, b.4.trans a.4.symm, b.5.trans a.5.symm, b.6.trans a.6.symm,
    b.7.trans a.7.symm, b.8.trans a.8.symm, fun s c => (b.9 s c).trans (a.9 s c).symm⟩
theorem after_fits {Γ : Ghost L} {s r x} (h : Fits (Γ s r) x) : Γ.after s r x = Γ := by
  have e {y} (u : y = Γ s r) : update Γ s (update (Γ s) r y) = Γ := by rw [u, update_eq_self, update_eq_self]
  cases x <;> refine e ?_
  exacts [rfl, h.symm, by obtain ⟨_, _, q⟩ := h; rw [q]; rfl, rfl, by obtain ⟨-, _, _, q⟩ := h; rw [q]; rfl, rfl]

/-! ## The log -/
section
variable {F : Prims E L kem.CT} {w w' : Log (scheme F)} {i : Seat L} {run : ℕ} {x : Input' L kem}
theorem attempts_mono (s : w.events ⊆ w'.events) : attempts w ⊆ attempts w' :=
  fun _ ⟨i, r, q, I, ⟨o, n, e⟩, a⟩ => ⟨i, r, q, I, ⟨o, n, s e⟩, a⟩
/-- The attempts of the log do not read outputs. -/
theorem attempts_add (w : Log (scheme F)) (o n o' n') : attempts (w.add (.step i run x o n)) = attempts (w.add (.step i run x o' n')) := by
  have one (o n o' n') : attempts (w.add (.step i run x o n)) ⊆ attempts (w.add (.step i run x o' n')) := fun _ ⟨j, r, q, I, ⟨u, v, e⟩, a⟩ => by
    rcases List.mem_cons.1 e with e | e
    · cases e; exact ⟨_, _, q, I, ⟨o', n', List.mem_cons_self⟩, a⟩
    · exact ⟨j, r, q, I, ⟨u, v, List.mem_cons_of_mem _ e⟩, a⟩
  exact (one ..).antisymm (one ..)
theorem corrupt_step (w : Log (scheme F)) (o n j) : (w.add (.step i run x o n)).Corrupt j ↔ w.Corrupt j := by simp [Log.Corrupt, Log.add]
theorem holds_mono (s : w.events ⊆ w'.events) {j} (h : Holds w j) : Holds w' j := by
  induction h with
  | dealt j => exact .dealt j
  | moved _ a b c d e f ih =>
    obtain ⟨_, _, a⟩ := a; obtain ⟨_, _, d⟩ := d; obtain ⟨_, _, _, f, f'⟩ := f
    exact .moved ih ⟨_, _, s a⟩ (s b) (s c) ⟨_, _, s d⟩ (s e) ⟨_, _, _, s f, f'⟩
theorem covered_mono (s : w.events ⊆ w'.events) (p : w'.pub = w.pub) {c} (h : Covered w c) : Covered w' c := by
  refine h.imp_right fun ⟨j, aux, a, b, e, r, t, x, y, ⟨o, n, d⟩, d'⟩ => ⟨j, aux, holds_mono s a, b, ?_, r, t, x, y, ⟨o, n, p ▸ s d⟩, s d'⟩
  rw [p]
  refine e.trans (card_le_card fun k u => mem_filter.2 ⟨(mem_filter.1 u).1, (mem_filter.1 u).2.imp
    (fun ⟨r, o, n, d⟩ => ⟨r, o, n, s d⟩) (mt fun v => ⟨⟨k, rfl, trivial⟩, fun ⟨y, a, b, c⟩ => v.2 ⟨y, a, s b, fun e => e.1⟩⟩)⟩)
end

namespace World
variable {G : World E L kem} {l l' : List (Hashed E L)} {w w' : Log (scheme G.F)} {b b' : Base L}
@[simp] theorem go_wide (i ek mark) (x : Wide.Call E L) (v m b) :
    go (G.chore i ek mark) (wide x) (v, m, b) = ((G.ask m b x).1, v, (G.ask m b x).2) := rfl
@[simp] theorem go_hand (i ek mark) (x : Deal.Call L) (v m b) :
    go (G.chore i ek mark) (hand x) (v, m, b) = ((G.deal m b x).1, v, (G.deal m b x).2) := rfl
theorem Began.mono {j r W msg} (h : G.Began w j r W msg) (s : w.events ⊆ w'.events) : G.Began w' j r W msg :=
  let ⟨u, v, e⟩ := h; ⟨u, v, s e⟩
theorem Link.frame {k s fx} (h : G.Link k w l m s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l') (g : Grows m m')
    (a : ∀ z (y : Wide.Slot E L), y.t.c = k.i.1 → m.slot k.i.2 z = some y → m'.slot k.i.2 z = some y)
    (c : ∀ B : Fixed E L, B.t.c = k.i.1 → m'.bound k.i.2 B = m.bound k.i.2 B ∧ m'.tries k.i.2 B = m.tries k.i.2 B) (f) :
    G.Link { k with f := f } w' l' m' s fx := by
  refine ⟨h.secrets, fun r t z d o y e => (h.coin r t z d o y e).imp_right (.imp fun _ => a _ _ rfl),
    fun r t z d o y e => (h.listed r t z d o y e).imp_right (.imp_right (.imp fun _ => .imp fun _ => a _ _ rfl)), h.strings,
    fun B e u => h.bound B e ((c B e).1 ▸ u), fun rid t kept e => ?_, fun rid t view x kept e => ?_,
    fun r t rid view μ x kept e => ?_, fun r t rid view live e => ?_, h.uses⟩
  · obtain ⟨B, u, z, v, e1, e2, e3⟩ := h.committed rid t kept e
    exact ⟨B, u, z, g.bound _ _ _ v, e1, e2, (c B (congrArg (·.c) e2).symm).2 ▸ e3⟩
  · obtain ⟨B, u, z, v, e1, e2, e3, e4, e5⟩ := h.ready rid t view x kept e
    exact ⟨B, u, z, g.bound _ _ _ v, e1, e2, e3, sl e4, (c B (congrArg (·.c) e2).symm).2 ▸ e5⟩
  · obtain ⟨W, msg, u, z, v, e1, e2, e3, e4, e5, e6, e7⟩ := h.opened r t rid view μ x kept e
    exact ⟨W, msg, u, z, g.bound _ _ _ v, e1, e2, e3, e4, e5, e6.mono sw, (c _ (congrArg (·.c) e2).symm).2 ▸ e7⟩
  · obtain ⟨W, msg, o, u, v, e1, e2, e3, e4, e5, ⟨x, e6⟩, e7⟩ := h.told r t rid view live e
    refine ⟨W, msg, o, u, (c _ (congrArg (·.c) e2).symm).1 ▸ v, e1, e2, e3, sl e4, e5.mono sw, ⟨x, sw e6⟩, fun y k' q => ?_⟩
    obtain ⟨y', f1, f2⟩ := e7 y k' q
    exact ⟨y', g.live f1, (c _ (congrArg (·.c) e2).symm).2 ▸ f2⟩
theorem Link.still {k s fx} (h : G.Link k w l m s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l') : G.Link k w' l' m s fx :=
  h.frame sw sl (.refl m) (fun _ _ _ => id) (fun _ _ => ⟨rfl, rfl⟩) k.f
/-- Records that were closed stay in the log. -/
theorem Logged.old {k k'} (h : G.Logged w m k) (good : Wide.Good G.P m) (g : Grows m m') (sw : w.events ⊆ w'.events) (sk : k ⊆ k') {j B a v y}
    (u : v ∈ (m.tries j B a).closed) (q : y ∈ m'.live j B a) : ∃ r msg, (m'.tries j B a).asked = some (y.W, msg) ∧
    G.Began w' j r y.W msg ∧ (∃ x, .step (B.t.c, j) r (.inr (.inl (.openers y.o))) (.inl (.valueShares x)) [] ∈ w'.events) ∧
    (∃ x, .step (B.t.c, j) r (.inr (.inl (.values v.1))) (.inl (.responseShares x)) [] ∈ w'.events) ∧
    (G.frees y v.2 → ((B.t.c, j), r, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈ k') := by
  obtain ⟨n, msg, e1, e2, ⟨x1, e3⟩, ⟨x2, e4⟩, e5⟩ := h.closed j B a v u y (Wide.live_back good.chain g (good.chain.closed u).1 q)
  exact ⟨n, msg, (g.tries ..).asked _ e1, e2.mono sw, ⟨x1, sw e3⟩, ⟨x2, sw e4⟩, fun f => sk (e5 f)⟩
theorem Logged.frame {k k'} (h : G.Logged w m k) (good : Wide.Good G.P m) (g : Grows m m') (tries : m'.tries = m.tries)
    (sw : w.events ⊆ w'.events) (sk : k ⊆ k') : G.Logged w' m' k' :=
  ⟨fun j B a y u => tries ▸ (h.asked j B a y (tries ▸ u)).imp_right (.imp fun _ e => e.mono sw),
    fun _ _ _ _ u _ q => h.old good g sw sk (tries ▸ u) q⟩
/-- Requests that take no attempt, fix no w and corrupt nobody keep the views tidy. -/
theorem Tidy.keep (h : Tidy m) (good : Wide.Good G.P m) (g : Grows m m') (marked : ∀ c, (m'.book c).marked = (m.book c).marked)
    (settled : m'.settled = m.settled) (asked : ∀ j B a, took m' j B a = took m j B a) : Tidy m' := by
  refine ⟨fun W n ⟨j, a, e⟩ c a' u => settled ▸ h.1 W n ⟨j, a, asked .. ▸ e⟩ (fun k q b v => asked .. ▸ c k (marked _ ▸ q) b v) a' u,
    fun B a H e k q _ u v => g.opened _ ?_⟩
  rw [settled] at e
  obtain ⟨-, -, -, -, W, -, -, t⟩ := good.pads.settled e
  obtain ⟨y, t, -⟩ := Option.map_eq_some_iff.1 (t k q)
  obtain ⟨-, -, -, ⟨u', e', -⟩, -⟩ := good.chain.asked t
  obtain rfl : u' = u := Option.some.inj ((g.at' e').symm.trans v)
  exact h.2 B a H e k q id u' e'

/-! ## The stores against the state below -/
variable {Cov Cov' : L.Place → Prop} {led led' : List (Mark L kem.CT)} {wait} {v v' v₀ : Vault L kem} {A}
theorem Placed.mono {c i j y} (h : G.Placed l b c i j y) (sl : l ⊆ l') (p : b'.pads = b.pads) (u : b'.values = b.values) :
    G.Placed l' b' c i j y := by
  cases y
  exacts [⟨h.1, h.2.1, p ▸ h.2.2⟩, ⟨h.1, h.2.1, u ▸ h.2.2.1, h.2.2.2.imp fun _ e => ⟨e.1.mono sl, e.2⟩⟩, h]
/-- The tie under larger lists, and after requests that give nothing and change no run. -/
theorem Tie.frame (h : G.Tie Cov led l wait v m b) (sc : ∀ c, Cov c → Cov' c) (sd : led ⊆ led') (sl : l ⊆ l')
    (full : ∀ s ∈ v.fallen, Cov' s.1 → s.2 ∈ (m'.book s.1).marked) (p : b'.pads = b.pads) (u : b'.values = b.values)
    (r : b'.r.runs = b.r.runs) (s : b'.s = b.s) : G.Tie Cov' led' l' wait v m' b' :=
  ⟨fun s o k x n e => (h.coin s o k x n e).imp_right (.imp_left (sc _)),
    fun c o i j k y e => (h.pair c o i j k y e).imp_right (.imp (sc _) (·.mono sl p u)),
    fun a k rid lo hi pad e => (h.point a k rid lo hi pad e).imp_right (.imp_right fun ⟨y, a1, a2, a3, a4, a5⟩ => ⟨y, r ▸ a1, a2, a3, sc _ a4, sc _ a5⟩),
    fun c i j k x e => let ⟨a, k, e1, e2⟩ := h.pads c i j k x (p ▸ e); ⟨a, k, sd e1, e2⟩,
    fun i j d t e => let ⟨a, k, e1, e2⟩ := h.values i j d t (u ▸ e); ⟨a, k, sd e1, e2⟩, full, s ▸ h.stock⟩
/-- A request that is no gift and no mark. -/
theorem Mid.ask (T : Tools) (h : G.Mid Cov led l A v₀ v m b) (apart : G.Apart l) (x : Wide.Call E L) (pre : G.Pre l A v.claimed m b x)
    (n : ∀ c y u, x ≠ .give c y u := by nofun) (n' : ∀ i, x ≠ .mark i := by nofun) :
    G.Mid Cov led l A v₀ v (G.ask m b x).2.1 (G.ask m b x).2.2 := by
  obtain ⟨γ, e⟩ := T.stays _ _ _ G m b x n n'
  exact ⟨T.keeps _ _ _ G _ _ _ m b x apart h.toLow pre, h.tie.frame (fun _ => id) (List.Subset.refl _) (List.Subset.refl _)
    (fun s a c => ((h.good.grows (G.ask_step m b x)).book _).marked (h.tie.full s a c)) (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e]),
    h.twin, h.shown, h.covers, h.backed⟩

/-! ## A step -/
variable {Γ : Ghost L} {s : Left G.F} {t : G.Right} {i : Seat L} {run : ℕ} {x : Input' L kem} {z : Seed}
theorem fillStage_marks (f : Marks L) (y : Output ⊕ Reply kem.CT) : f.after (t.core i) run y = f.after (t.h.core i) run y := by
  unfold Marks.after Right.core
  cases e : (t.h.core i).runs run <;> simp only [e, fillStage]
  all_goals rcases y with _ | y <;> (try cases y) <;> rfl
section
variable (S : G.Starts Γ s t i run x z)
include S
theorem Starts.honest : ¬ s.g.log.Corrupt i := S.steps.1
theorem Starts.core : s.g.core i = t.core i := S.rel.core i S.honest
theorem Starts.seat : (t.h.core i).seat = i ∧ (t.h.core i).table = G.T := by
  have := S.sane.seat i; rw [S.core, S.rel.alike.keys.2.2] at this; exact this
theorem Starts.free : t.m.Free i.1 i.2 := ⟨S.rel.calm, fun c => S.honest ((S.rel.under i.1).2.1 _ c)⟩
theorem Starts.apart : G.Apart (G.after s i run x z).2.g.trace.hashed := ⟨S.calm.1.1, S.rel.alike.keys.2.1 ▸ S.calm.1.2.2⟩
omit S in
theorem covered_after {c} (h : Covered s.g.log c) : Covered (G.after s i run x z).2.g.log c :=
  covered_mono (w := s.g.log) (w' := (G.after s i run x z).2.g.log) (List.subset_cons_self ..) rfl h
/-- A committee of the key has each corrupted party marked. -/
theorem Starts.marked {c j} (h : Covered (G.after s i run x z).2.g.log c) : j ∈ (t.m.book c).marked ↔ s.g.log.Corrupt (c, j) :=
  ⟨(S.rel.under c).2.1 j, (S.rel.under c).2.2 ((congrArg card (filter_congr fun _ _ => (corrupt_step ..).symm)).trans_lt (S.fit c h)) j⟩
theorem Starts.tie (sd : s.l ⊆ (G.after s i run x z).2.l) (sl : s.g.trace.hashed ⊆ (G.after s i run x z).2.g.trace.hashed) :
    G.Tie (Covered (G.after s i run x z).2.g.log) (G.after s i run x z).2.l (G.after s i run x z).2.g.trace.hashed (fun _ _ _ _ => False)
      t.h.vault t.m t.b :=
  S.rel.tie.frame (fun _ => covered_after) sd sl (fun j a c => (S.marked c).2 ((S.sane.fallen j).1 (S.rel.same.fallen ▸ a))) rfl rfl rfl rfl
theorem Starts.low (sl : s.g.trace.hashed ⊆ (G.after s i run x z).2.g.trace.hashed) :
    G.Low (G.after s i run x z).2.g.trace.hashed (attempts (G.after s i run x z).2.g.log) t.h.vault.claimed t.m t.b :=
  S.rel.low.mono sl (attempts_mono (List.subset_cons_self ..)) fun _ => id
theorem Starts.cap : (attempts (G.after s i run x z).2.g.log).ncard ≤ 2 ^ 60 := attempts_add .. ▸ S.steps.2.1.2.1
variable {y c c' tr k}
theorem Starts.alike (share : ∀ j, b'.s.share (0, j) = t.b.s.share (0, j)) :
    G.Alike (s.stepped i run x z y c tr v led) (t.stepped i run x z y c' k v' m' b') := by
  have a := S.rel.alike
  refine ⟨?_, ?_, ?_, ?_, a.keys, fun j => ⟨?_, (a.start j).2⟩, attempts_add .. ▸ S.steps.2.1.2.1, ?_⟩
  iterate 3 simp only [Left.stepped, Right.stepped, a.log, a.roll, a.past]
  · simp only [Left.stepped, Right.stepped, a.marks, S.core, fillStage_marks]
  · refine (a.start j).1.trans ?_
    by_cases e : j.1 = 0
    · exact congrArg _ (by rw [show j = (0, j.2) from Prod.ext e rfl]; exact (share _).symm)
    · simp only [Right.stepped, withShare, (a.start j).2 e, Option.map_none]
  · have := S.steps.2.1.2.2
    rcases x with (_ | _ | _ | _ | _) | _ <;> exact this
theorem Starts.under (marked : ∀ c, (m'.book c).marked = (t.m.book c).marked) :
    G.Under (s.stepped i run x z y c tr v led).g.log fun c => (m'.book c).marked := by
  have : (s.stepped i run x z y c tr v led).g.log.Corrupt = s.g.log.Corrupt := funext fun _ => propext (corrupt_step ..)
  simpa only [Under, this, marked] using S.rel.under
/-- Batches and attempts after a step that begins none and changes none. -/
theorem Starts.signs (g : Grows t.m m') (slot : m'.slot = t.m.slot) (bound : m'.bound = t.m.bound) (tries : m'.tries = t.m.tries)
    (next : m'.next = t.m.next) (hashed : s.g.trace.hashed ⊆ tr.hashed) (strings : s.g.trace.strings ⊆ tr.strings)
    (log : t.h.vault.log ⊆ v'.log) (fallen : v.fallen = s.v.fallen)
    (keys : ∀ j, s.g.marks.holds j → v.origin j = s.v.origin j ∧ (v.ring j).held = (s.v.ring j).held)
    (holds : ∀ j ≠ i, (s.g.marks.after (s.g.core i) run y).holds j = s.g.marks.holds j)
    (link : (s.g.marks.after (s.g.core i) run y).holds i → ∀ p ∈ c'.held, G.Link ⟨i, p.secrets.handle, b'.s.share i⟩
      (s.stepped i run x z y c tr v led).g.log tr.hashed m' p (t.h.notes.fixed i)) :
    G.Signs (s.stepped i run x z y c tr v led) (t.stepped i run x z y c' t.h.notes v' m' b') := by
  have r := S.rel.signs
  have sub : s.g.log.events ⊆ (s.stepped i run x z y c tr v led).g.log.events := List.subset_cons_self ..
  refine ⟨(next ▸ r.next).trans (Nat.le_add_left ..), fun j u p e => ?_, fun j u p e n a d => ?_, tries ▸ r.tries,
    fun j B a W e => r.views j B a W (by rw [took, ← tries]; exact e), fun j n h p e => ?_,
    r.logged.frame S.rel.low.good g tries sub (List.subset_append_right ..)⟩
  · obtain ⟨a1, d, a2, a3⟩ := r.strings j u p (slot ▸ e)
    refine ⟨strings a1, d, ?_, a3⟩
    by_cases q : (p.t.c, j) = i
    · simp only [Left.stepped, q, update_self]; exact List.mem_cons_of_mem _ (q ▸ a2)
    · simpa only [Left.stepped, update_of_ne q] using a2
  · have e' : t.m.slot j u = some p := slot ▸ e
    have h : s.g.marks.holds (p.t.c, j) := by
      have := (S.rel.deals.name _).symm.trans (S.rel.low.good.slots.held e')
      split_ifs at this; assumption
    exact ((r.coins j u p e' (mt (corrupt_step ..).2 n) a d).mono log).congr fallen (keys _ h).1 (keys _ h).2
  · by_cases q : j = i
    · subst q; simp only [Right.stepped, update_self] at e; exact link h p e
    · simp only [Right.stepped, update_of_ne q] at e
      exact (r.link j (mt (corrupt_step ..).2 n) (holds j q ▸ h) p e).frame sub hashed g (fun _ _ _ => slot ▸ id)
        (fun _ _ => by rw [bound, tries]; exact ⟨rfl, rfl⟩) _
end
end World
end Graupel.Reshare.Moves.Mirror
