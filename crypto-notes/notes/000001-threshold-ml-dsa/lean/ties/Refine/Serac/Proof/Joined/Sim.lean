import Refine.Serac.Statement.Kinds
import Refine.Serac.Proof.Turns
import Refine.NunatakCores.Proof.Batch.Safe.Turns
import Refine.NunatakCores.Proof.Batch.Engine
/-! # Turns beside the engine's state of a target -/
noncomputable section
namespace Refine.Serac.Proof.Joined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch.Build (vec vec_val)
open Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores.Prep (Still)
open Refine.NunatakCores.Prep.Sound (Ok Extra sized_of take_extra send_extra finish_extra start_extra form_next)
open Turn
variable {α β : Type} {aes : Cipher} {r r' : run.Run} {x x' : Party} {w : Wire} {u : Public} {p : Place}

theorem map_ok' (f : α → β) (a : α) : f <$> (ok a : Result α) = ok (f a) := bind_tc_ok a fun b => ok (f b)

/-! ## Reads -/
/-- The step reads r, does not halt, and a value meets Q. -/
def Finds (t : Turn α) (r : run.Run) (Q : α → Prop) : Prop := ∃ e, t r = some (e, r) ∧ ∀ a, e = .ok a → Q a
namespace Finds
variable {t : Turn α} {f : α → Turn β} {Q : α → Prop} {R : β → Prop}
theorem pure {a : α} (h : Q a) : Finds (pure a) r Q := ⟨.ok a, rfl, fun _ e => by cases e; exact h⟩
theorem throw (e : Abort) : Finds (throw e : Turn α) r Q := ⟨.error e, rfl, fun _ e => by cases e⟩
theorem bind (h : Finds t r Q) (k : ∀ a, Q a → Finds (f a) r R) : Finds (t >>= f) r R := by
  obtain ⟨e | a, h1, h2⟩ := h
  · exact ⟨.error e, by rw [turn_bind, h1]; rfl, fun _ e => by cases e⟩
  · obtain ⟨e, k1, k2⟩ := k a (h2 a rfl)
    exact ⟨e, by rw [turn_bind, h1]; exact k1, k2⟩
theorem mono {Q' : α → Prop} (h : Finds t r Q) (i : ∀ a, Q a → Q' a) : Finds t r Q' := let ⟨e, a, b⟩ := h; ⟨e, a, fun c d => i c (b c d)⟩
theorem map {g : α → β} (h : Finds t r fun a => R (g a)) : Finds (g <$> t) r R := by rw [turn_map]; exact h.bind fun _ => .pure
theorem need {c : Prop} {f : Unit → Turn β} (hc : c) (h : Finds (f ()) r R) : Finds (need c >>= f) r R :=
  bind (Q := fun _ => True) ⟨.ok (), if_pos hc, fun _ _ => trivial⟩ fun _ _ => h
theorem look {g : run.Run → Option α} {a} (e : g r = some a) (h : Q a) : Finds (look g) r Q :=
  ⟨.ok a, by simp [Turn.look, e], fun _ e => by cases e; exact h⟩
theorem refuses {e : Except Abort α} (h : ∀ a, e = .ok a → Q a) : Finds (refuses e) r Q := ⟨e, rfl, h⟩
theorem plan : Finds plan r (· = r.plan) := look rfl rfl
theorem done : Finds done r (· = r.done.val) := look rfl rfl
theorem mapM {l : List α} {f : α → Turn β} {S : α → β → Prop} (h : ∀ a ∈ l, Finds (f a) r (S a)) : Finds (l.mapM f) r (List.Forall₂ S l) := by
  induction l with
  | nil => exact .pure .nil
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (h a (by simp)).bind fun b hb => (ih fun c hc => h c (by simp [hc])).bind fun _ hu => .pure (.cons hb hu)
theorem foldlM {σ : Type} {l : List α} {f : σ → α → Turn σ} (I : σ → Prop) {s : σ} (h0 : I s) (h : ∀ s, ∀ a ∈ l, I s → Finds (f s a) r I) :
    Finds (l.foldlM f s) r I := by
  induction l generalizing s with
  | nil => exact .pure h0
  | cons a l ih => rw [List.foldlM_cons]; exact (h s a (by simp) h0).bind fun s' hs => ih hs fun s b hb => h s b (by simp [hb])
end Finds

section
variable (R : Batch.Runs r x)
include R
theorem plan_eq : r.plan = x.plan := R.fixed.1
theorem done_eq : r.done.val = x.done := R.view.2.2.1
theorem point_finds {ring c} (i : IsWire x.plan w.val ring c) :
    Finds (point w) r fun d => d.2 = c ∧ IsVec (deg x.plan) (deg x.plan) ring c d.1 (x.mem.points w.val) := by
  obtain ⟨a, rfl, rfl⟩ := i
  have l : w.val < r.store.points.val.length := R.store.points.1 ▸ a
  refine .look (a := (r.store.points.val[w.val], (node x.plan w.val).count.val)) ?_ ⟨rfl, R.store.points.2 _ l⟩
  simp [plan_eq R, l, a, node]
theorem value_finds {ring c} (i : IsWire x.plan w.val ring c) :
    Finds (value w) r fun d => d.2 = c ∧ IsVec (deg x.plan) 1 ring c d.1 (x.mem.values w.val) := by
  obtain ⟨a, rfl, rfl⟩ := i
  have l : w.val < r.store.values.val.length := R.store.values.1 ▸ a
  refine .look (a := (r.store.values.val[w.val], (node x.plan w.val).count.val)) ?_ ⟨rfl, R.store.values.2 _ l⟩
  simp [plan_eq R, l, a, node]
theorem told_finds {ring c} (i : IsShown x.plan u.val ring c) :
    Finds (told u) r fun d => d.2 = c ∧ IsVec (deg x.plan) 1 ring c d.1 (x.mem.publics u.val) := by
  obtain ⟨a, rfl, rfl, np⟩ := i
  have l : u.val < r.store.publics.val.length := R.store.publics.1 ▸ a
  refine .look (a := (r.store.publics.val[u.val], (Batch.shown x.plan u.val).count.val)) ?_ ⟨rfl, (R.store.publics.2 _ l).resolve_right (fun c => np c.1)⟩
  simp [plan_eq R, l, a, Batch.shown]
theorem replied_finds (a : p.val < x.plan.steps.val.length) (k : (step x.plan p.val).kind = .Loose r.me)
    (d : (step x.plan p.val).round.val ≤ x.done) : Finds (replied p) r fun y => y.2 = (step x.plan p.val).count.val ∧
      IsVec (deg x.plan) 1 (step x.plan p.val).ring (step x.plan p.val).count.val y.1 (x.mem.handed p.val) := by
  have l : p.val < r.store.handed.val.length := R.store.handed.1 ▸ a
  refine .look (a := (r.store.handed.val[p.val], (step x.plan p.val).count.val)) ?_ ⟨rfl, R.store.handed.2 _ l⟩
  have e : step x.plan p.val = x.plan.steps.val[p.val] := by simp [step, a]
  rw [e] at k d ⊢
  simp [plan_eq R, done_eq R, l, a, k, d]
end
section
variable {m n c : ℕ} {d : store.Data} {v : Vec}
theorem bitWords_finds (h : IsVec m n .Bit c d v) (t : v.There) (hc : c < 2 ^ 32) : Finds (bitWords n (d, c)) r fun _ => True := by
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h <;> try exact absurd rfl t
  exact .need ⟨h.2.1, hc⟩ (.pure trivial)
theorem planes_finds (h : IsVec m m .Bit c d v) (t : v.There) (hc : c < 2 ^ 32) : Finds (planes m (d, c)) r (·.length = c) :=
  .map ((bitWords_finds h t hc).mono fun _ _ => by simp [lanesOf])
theorem clear_finds (h : IsVec m 1 .Bit c d v) (t : v.There) (hc : c < 2 ^ 32) : Finds (clear (d, c)) r (·.length = c) :=
  .map ((bitWords_finds h t hc).mono fun _ _ => by simp)
theorem residues_finds (h : IsVec m n .Residue c d v) (t : v.There) (hc : c < 2 ^ 32) :
    Finds (residues (d, c)) r fun l => l.length = c ∧ v = .q l := by
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h <;> try exact absurd rfl t
  exact .need ⟨h.2.1, hc, h.2.2.1⟩ (.pure ⟨by simp [h.2.1], by rw [h.2.2.2]⟩)
theorem overK_finds (h : IsVec m n .K c d v) (t : v.There) (hc : c < 2 ^ 32) : Finds (overK (d, c)) r (·.length = c) := by
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h <;> try exact absurd rfl t
  exact .need ⟨h.2.1, hc⟩ (.pure (by simp [elsK, h.2.1]))
theorem overF_finds (h : IsVec m n .F c d v) (t : v.There) (hc : c < 2 ^ 32) : Finds (overF (d, c)) r (·.length = c) := by
  cases d <;> cases v <;> simp only [IsVec, reduceCtorEq, false_and, exists_false] at h <;> try exact absurd rfl t
  exact .need ⟨h.2.1, hc, h.2.2.1⟩ (.pure (by simp [elsF, h.2.1]))
end
theorem wire_small {P : Plan} (h : Plain P) {w ring c} (i : IsWire P w ring c) : 0 < c ∧ c < 2 ^ 32 :=
  i.2.2 ▸ ⟨(h.nodes w i.1).2.1, (h.nodes w i.1).2.2.1⟩
theorem shown_small {P : Plan} (h : Plain P) {u ring c} (i : IsShown P u ring c) : c < 2 ^ 32 := i.2.2.1 ▸ (h.publics u i.1).2
theorem step_small {P : Plan} (h : Plain P) {p} (i : p < P.steps.val.length) : (step P p).count.val < 2 ^ 32 := (h.steps p i).2.2.1
/-- A read of a vector that is there, with the reader g of its kind. -/
theorem read_finds {t : Turn (store.Data × ℕ)} {g : store.Data × ℕ → Turn α} {c} {S : store.Data → Prop} {Q}
    (h : Finds t r fun d => d.2 = c ∧ S d.1) (k : ∀ d, S d → Finds (g (d, c)) r Q) : Finds (t >>= g) r Q :=
  h.bind fun ⟨d, _⟩ ⟨e, s⟩ => by cases e; exact k d s

/-! ## Gifts -/
/-- The run holds a state that the engine reaches, between a reply and the next message. -/
structure Sim (aes : Cipher) (r : run.Run) (x : Party) : Prop where
  runs : Batch.Runs r x
  reached : Reached aes x
  ok : Ok x
/-- x' follows x by gifts. -/
def Later (x x' : Party) : Prop := Still x x' ∧ More x.mem x'.mem
theorem Later.refl (x : Party) : Later x x := ⟨.refl x, .refl _⟩
theorem Later.trans {x y z : Party} (a : Later x y) (b : Later y z) : Later x z := ⟨a.1.trans b.1, a.2.trans b.2⟩
theorem Later.plan (a : Later x x') : x'.plan = x.plan := a.1.1
theorem Later.me (a : Later x x') : x'.me = x.me := a.1.2.1
theorem Later.done (a : Later x x') : x'.done = x.done := a.1.2.2.2.1
/-- The step does not halt, the states stay beside each other, and a value meets Q. -/
def Goes (aes : Cipher) (t : Turn α) (r : run.Run) (x : Party) (Q : α → Party → Prop) : Prop :=
  ∃ e r' x', t r = some (e, r') ∧ Sim aes r' x' ∧ Later x x' ∧ ∀ a, e = .ok a → Q a x'
namespace Goes
variable {t : Turn α} {f : α → Turn β} {Q : α → Party → Prop} {R : β → Party → Prop}
theorem read {Q : α → Prop} (h : Sim aes r x) (g : Finds t r Q) : Goes aes t r x fun a y => Q a ∧ y = x :=
  let ⟨e, a, b⟩ := g; ⟨e, r, x, a, h, .refl x, fun c d => ⟨b c d, rfl⟩⟩
theorem mono {Q' : α → Party → Prop} (h : Goes aes t r x Q) (i : ∀ a y, Later x y → Q a y → Q' a y) : Goes aes t r x Q' :=
  let ⟨e, r', x', a, b, c, d⟩ := h; ⟨e, r', x', a, b, c, fun u v => i u x' c (d u v)⟩
theorem pure {a : α} (h : Sim aes r x) (q : Q a x) : Goes aes (pure a) r x Q :=
  ⟨.ok a, r, x, rfl, h, .refl x, fun _ e => by cases e; exact q⟩
theorem throw (h : Sim aes r x) (e : Abort) : Goes aes (throw e : Turn α) r x Q := ⟨.error e, r, x, rfl, h, .refl x, fun _ e => by cases e⟩
theorem bind (h : Goes aes t r x Q) (k : ∀ a s y, Sim aes s y → Later x y → Q a y → Goes aes (f a) s y R) : Goes aes (t >>= f) r x R := by
  obtain ⟨e | a, s, y, h1, h2, h3, h4⟩ := h
  · exact ⟨.error e, s, y, by rw [turn_bind, h1]; rfl, h2, h3, fun _ e => by cases e⟩
  · obtain ⟨e, s', y', k1, k2, k3, k4⟩ := k a s y h2 h3 (h4 a rfl)
    exact ⟨e, s', y', by rw [turn_bind, h1]; exact k1, k2, h3.trans k3, k4⟩
/-- After a read the states are the same. -/
theorem after {Q : α → Prop} (g : Finds t r Q) (k : ∀ a, Q a → Goes aes (f a) r x R) (h : Sim aes r x) : Goes aes (t >>= f) r x R := by
  obtain ⟨e | a, h1, h2⟩ := g
  · exact ⟨.error e, r, x, by rw [turn_bind, h1]; rfl, h, .refl x, fun _ e => by cases e⟩
  · obtain ⟨e, s', y', k1, k⟩ := k a (h2 a rfl)
    exact ⟨e, s', y', by rw [turn_bind, h1]; exact k1, k⟩
theorem need {c : Prop} {f : Unit → Turn β} (hc : c) (h : Goes aes (f ()) r x R) : Goes aes (need c >>= f) r x R := by
  obtain ⟨e, s, y, h1, h⟩ := h
  exact ⟨e, s, y, by rw [turn_bind, Turn.need, if_pos hc]; exact h1, h⟩
theorem map {g : α → β} (h : Goes aes t r x fun a => R (g a)) : Goes aes (g <$> t) r x R := by
  rw [turn_map]; exact h.bind fun _ _ _ s _ q => .pure s q
/-- A fold, with an invariant on the items done. -/
theorem foldlM {σ : Type} {l : List α} {f : σ → α → Turn σ} (I : List α → σ → Party → Prop) {s : σ} (h : Sim aes r x) (h0 : I [] s x)
    (k : ∀ pre a post s r y, l = pre ++ a :: post → Sim aes r y → Later x y → I pre s y → Goes aes (f s a) r y (I (pre ++ [a]))) :
    Goes aes (l.foldlM f s) r x (I l) := by
  suffices ∀ post pre s r y, l = pre ++ post → Sim aes r y → Later x y → I pre s y → Goes aes (post.foldlM f s) r y (I l) from
    this l [] s r x rfl h (.refl x) h0
  intro post
  induction post with
  | nil => exact fun pre s r y e a _ c => .pure a (by simpa [e] using c)
  | cons a post ih =>
    intro pre s r y e h l i
    rw [List.foldlM_cons]
    exact (k pre a post s r y e h l i).bind fun s' r' y' h' l' i' => ih (pre ++ [a]) s' r' y' (by simp [e]) h' (l.trans l') i'
/-- Steps in turn, each of which leaves a fact that later gifts keep. -/
theorem forM {l : List α} {f : α → Turn Unit} (S : α → Party → Prop) (h : Sim aes r x) (lasts : ∀ a y z, Later y z → S a y → S a z)
    (k : ∀ a ∈ l, ∀ r y, Sim aes r y → Later x y → Goes aes (f a) r y fun _ => S a) : Goes aes (l.forM f) r x fun _ y => ∀ a ∈ l, S a y := by
  rw [forM_fold]
  refine foldlM (fun pre _ y => ∀ a ∈ pre, S a y) h (by simp) fun pre a post s r y e hs l i => (k a (by simp [e]) r y hs l).mono ?_
  intro _ z lz sz b hb
  rcases List.mem_append.1 hb with hb | hb
  · exact lasts b y z lz (i b hb)
  · cases List.mem_singleton.1 hb; exact sz
end Goes

theorem until_of (R : Batch.Runs r x) {n} (h : x.Until n) : Until r n := ⟨R.view.2.1 ▸ h.1, done_eq R ▸ h.2⟩
theorem Sim.next (h : Sim aes r x) (R : Batch.Runs r' x') (g : Gift x x') (n : NunatakCores.Prep.Sound.Next x x') : Sim aes r' x' ∧ Later x x' :=
  ⟨⟨R, .gift x x' h.reached g, n.1⟩, n.2⟩
theorem give_goes (h : Sim aes r x) {ring c d v} (m : x.MayGive w.val ring c) (i : IsVec (deg x.plan) (deg x.plan) ring c d v) (t : v.There)
    (hz : ∀ n, ring ≠ .Z n ∧ ring ≠ .L n := by simp) : Goes aes (give w ring c d) r x fun _ y => y = x.give w.val v := by
  have R := h.runs
  have g : Gift x (x.give w.val v) := .give _ _ _ d v m i t (by rintro k l rfl; cases d <;> simp_all [IsVec])
  obtain ⟨⟨a, rfl, rfl⟩, o, un⟩ := id m
  have R' : Batch.Runs { r with store.points := vec (r.store.points.val.set w.val d) } (x.give w.val v) := R.staged.put
    (R.store.set_point i (set_val ..) (by rintro k l rfl; cases d <;> simp_all [IsVec]))
  obtain ⟨s, l⟩ := h.next R' g (h.ok.grows (grows_points (by rintro ⟨_, _, e⟩; simp [o] at e) t
    (fun b => isK_of_isVec (b ▸ i) t) fun _ => un.2) (fun _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl)
  refine ⟨.ok (), _, _, if_pos ?_, s, l, fun _ _ => rfl⟩
  rw [plan_eq R]
  exact ⟨a, R.store.points.1 ▸ a, rfl, rfl, (wire_small h.ok.plain m.1).2, o, until_of R un⟩
theorem isVec_bits (m : ℕ) (y : List Bool) (hy : y.length < 2 ^ 32) : ∃ l, IsVec m 1 .Bit y.length (.Words (vec (packed y))) (.k l) := by
  have := planes_packed (m := m) (n := 1) (c := y.length) (l := packed y) (fun _ => y) (fun _ => rfl) fun a ha i _ => by
    obtain rfl : a = 0 := by omega
    simpa using bit_packed y i
  refine ⟨lanesOf m 1 y.length (packed y), rfl, ?_⟩
  rw [vec_val (by rw [packed_length]; omega)]
  simpa using this
theorem reveal_goes (h : Sim aes r x) {y : List Bool} (m : x.MayShow u.val y.length) :
    Goes aes (reveal u y) r x fun _ z => (z.mem.publics u.val).There := by
  have R := h.runs
  have hy := shown_small h.ok.plain m.1
  obtain ⟨l, i⟩ := isVec_bits (deg x.plan) y hy
  have R' : Batch.Runs { r with store.publics := vec (r.store.publics.val.set u.val (.Words (vec (packed y)))) } (x.show u.val (.k l)) :=
    R.staged.put (R.store.set_public (.inl (m.1.2.1.symm ▸ m.1.2.2.1.symm ▸ i)) (set_val ..))
  obtain ⟨s, la⟩ := h.next R' (.show _ _ _ _ m i (k_there _)) (h.ok.grows (grows_publics (k_there _) fun _ => isK_k _) (fun _ _ _ => rfl)
    (fun _ _ => rfl) fun a e => Function.update_of_ne (by rintro rfl; cases m.1.2.1.symm.trans e) ..)
  refine ⟨.ok (), _, _, if_pos ?_, s, la, fun _ _ => by simpa [Party.show] using k_there l⟩
  rw [plan_eq R]
  exact ⟨m.1.1, R.store.publics.1 ▸ m.1.1, m.1.2.2.1, hy, m.2.1, until_of R m.2.2⟩
theorem enter_goes (h : Sim aes r x) {y : List Bool} (m : x.MayEnter w.val .Bit y.length) (ng : (node x.plan w.val).op ≠ .Given) :
    Goes aes (enter w y) r x fun _ _ => True := by
  have R := h.runs
  have hy := (wire_small h.ok.plain m.1).2
  obtain ⟨l, i⟩ := isVec_bits (deg x.plan) y hy
  have R' : Batch.Runs { r with store.values := vec (r.store.values.val.set w.val (.Words (vec (packed y)))) } (x.enter w.val (.k l)) :=
    R.staged.put (R.store.set_value (m.1.2.1.symm ▸ m.1.2.2.symm ▸ i) (set_val ..))
  obtain ⟨s, la⟩ := h.next R' (.enter _ _ _ _ _ m i (k_there _)) (h.ok.grows (grows_values (k_there _) (fun _ => isK_k _) m.2.1) (fun _ _ _ => rfl)
    (fun u e => Function.update_of_ne (by rintro rfl; cases m.1.2.1.symm.trans e) ..) fun _ _ => rfl)
  refine ⟨.ok (), _, _, if_pos ?_, s, la, fun _ _ => trivial⟩
  have me := me_lt h.ok.good.1
  have := h.ok.plain.n_le
  rw [plan_eq R, R.fixed.2.1]
  refine ⟨m.1.1, R.store.values.1 ▸ m.1.1, m.1.2.1, m.1.2.2, hy, by omega, m.2.1, ?_⟩
  have o := m.2.2
  split at o
  · rename_i e
    exact absurd e ng
  · rename_i U e; exact .inr ⟨⟨U, e⟩, until_of R o⟩
  · rename_i e; exact .inl ⟨e, o.1, until_of R o.2⟩
  · exact o.elim
theorem hand_goes (h : Sim aes r x) {ring c d v} (m : x.MayHand p.val ring c) (i : IsVec (deg x.plan) 1 ring c d v) (t : v.There)
    (kind : (∃ c, (step x.plan p.val).kind = .Cut c) ∨ ∃ v, (step x.plan p.val).kind = .Loose v) : Goes aes (hand p ring c d) r x fun _ _ => True := by
  have R := h.runs
  obtain ⟨a, rfl, rfl, un, k⟩ := id m
  have one := (h.ok.plain.steps _ a).2.2.2.1
  have R' : Batch.Runs { r with store.handed := vec (r.store.handed.val.set p.val d) } (x.hand p.val v) :=
    R.staged.put (R.store.set_handed i (set_val ..))
  obtain ⟨s, l⟩ := h.next R' (.hand _ _ _ d v m i t) (h.ok.grows (grows_handed _) (fun b hb e => Function.update_of_ne (a := b) (a' := p.val) (by
    rintro rfl
    have := un.2
    omega) ..) (fun _ _ => rfl) fun _ _ => rfl)
  refine ⟨.ok (), _, _, if_pos ?_, s, l, fun _ _ => trivial⟩
  rw [plan_eq R]
  exact ⟨a, R.store.handed.1 ▸ a, rfl, rfl, step_small h.ok.plain a, kind, one, until_of R un⟩
theorem val_u32 {n : ℕ} (h : n < 2 ^ 32) : (u32 n).val = n := (BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt h)
theorem isVec_q (m n : ℕ) (y : List Fq) (hy : y.length < 2 ^ 32) : ∃ l, IsVec m n .Residue y.length (dataQ y) (.q l) := by
  refine ⟨_, rfl, by rw [vec_val (by simpa)]; simp, ?_, rfl⟩
  rw [vec_val (by simpa)]
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  have := ZMod.val_lt b
  rw [val_u32 (this.trans (by norm_num))]; exact this
theorem isVec_k (m n : ℕ) (y : List K) (hy : y.length < 2 ^ 32) : ∃ l, IsVec m n .K y.length (dataK y) (.k l) :=
  ⟨_, rfl, by rw [vec_val (by simpa)]; simp, rfl⟩
theorem isVec_f (m n : ℕ) (y : List F) (hy : y.length < 2 ^ 32) : ∃ l, IsVec m n .F y.length (dataF y) (.f l) := by
  refine ⟨_, rfl, by rw [vec_val (by simpa)]; simp, ?_, rfl⟩
  rw [vec_val (by simpa)]
  intro a ha c hc
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  rw [Array.make, Array.from_val] at hc
  obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hc
  have : (fCoeffs b)[i.val]! < q := by
    have s : (fCoeffs b).length = 11 ∧ (∀ z ∈ fCoeffs b, z < q) ∧ _ := Batch.fCoeffs_spec b
    rw [getElem!_pos _ _ (by rw [s.1]; exact i.2)]
    exact s.2.1 _ (List.getElem_mem _)
  rw [val_u32 (this.trans (by norm_num))]; exact this
theorem q_there (l : List Fq) : (Vec.q l).There := by simp [Vec.There]
theorem f_there (l : List F) : (Vec.f l).There := by simp [Vec.There]
theorem give_there {v : Vec} (t : v.There) : ((x.give w.val v).mem.points w.val).There := by simpa [Party.give] using t
theorem giveResidues_goes (h : Sim aes r x) {y : List Fq} (m : x.MayGive w.val .Residue y.length) :
    Goes aes (giveResidues w y) r x fun _ z => (z.mem.points w.val).There :=
  let ⟨_, i⟩ := isVec_q _ _ y (wire_small h.ok.plain m.1).2
  (give_goes h m i (q_there _)).mono fun _ _ _ e => e ▸ give_there (q_there _)
theorem giveF_goes (h : Sim aes r x) {y : List F} (m : x.MayGive w.val .F y.length) :
    Goes aes (giveF w y) r x fun _ z => (z.mem.points w.val).There :=
  let ⟨_, i⟩ := isVec_f _ _ y (wire_small h.ok.plain m.1).2
  (give_goes h m i (f_there _)).mono fun _ _ _ e => e ▸ give_there (f_there _)
theorem deg_le {P : Plan} : deg P ≤ 8 := by unfold deg degreeOf degree; split_ifs <;> omega
theorem giveBits_goes (h : Sim aes r x) {y : List K} (m : x.MayGive w.val .Bit y.length) :
    Goes aes (giveBits (deg x.plan) w y) r x fun _ z => (z.mem.points w.val).There := by
  have hy := (wire_small h.ok.plain m.1).2
  have dl := @deg_le x.plan
  set n := deg x.plan
  set f := fun c => y.map fun a => (coords n a).testBit c
  have hw (a) : (packed (f a)).length = (y.length + 63) / 64 := by simp [packed_length, f]
  have := planes_packed (m := n) (n := n) (c := y.length) (l := (List.range n).flatMap fun a => packed (f a)) f (by simp [f]) fun a ha i hi => by
    rw [bit_flatMap _ hw _ _ _ ha (by omega), bit_packed]
  have i : IsVec n n .Bit y.length (.Words (vec ((List.range n).flatMap fun a => packed (f a)))) (.k _) :=
    ⟨rfl, by rw [vec_val (by rw [this.1]; have := Nat.mul_le_mul_right ((y.length + 63) / 64) dl; omega)]; exact this⟩
  refine .after (.look rfl (Q := (· = r)) rfl) (fun s e => ?_) h
  subst e
  exact .need h.runs.fixed.2.2.2.2 ((give_goes h m i (k_there _)).mono fun _ _ _ e => e ▸ give_there (k_there _))
/-- settle forms the sums that can be formed. -/
theorem settle_goes [seed_engine.Ext] (h : Sim aes r x) : Goes aes settle r x fun _ y => y = x.form := by
  obtain ⟨⟨o, s⟩, e, m, R⟩ := spec_imp_exists (NunatakCores.Prep.finishes h.ok.W r x h.ok.good.1.1 h.runs).1
  have t : x.settle = (.ok (), x.form) := by rw [Party.settle, if_pos h.ok.ready]; rfl
  rw [t] at m R
  have ex : ∃ a, run.Run.settle r = .ok a := ⟨_, e⟩
  have c : ex.choose = (o, s) := Result.ok_injective (ex.choose_spec.symm.trans e)
  cases o with
  | Err _ => exact m.elim
  | Ok _ =>
    have n := form_next h.ok
    exact ⟨.ok (), s, x.form, by rw [settle, dif_pos ex, c], ⟨R, by simpa [t] using Reached.settle x h.reached, n.1⟩, n.2, fun _ _ => rfl⟩

/-! ## Rounds -/
/-- Points other than bits last to the end. -/
def Lasting (x : Party) : Prop := x.stage = .Verdict ∨ x.stage = .Passed → ∀ w < x.plan.own_wires.val, Free x.plan w →
  (node x.plan w).ring ≠ .Bit → (node x.plan w).ready.val ≤ x.done → (x.mem.points w).There
/-- The run between two calls, at a preparer. -/
structure Between (aes : Cipher) (r : run.Run) (x : Party) : Prop where
  runs : Batch.Runs r x
  reached : Reached aes x
  extra : Extra x
  lasting : Lasting x
  prepares : x.Prepares
theorem Between.engaged [serac.Ext] (h : Between aes r x) : Engaged aes r := ⟨x, h.reached, h.runs⟩
theorem send_lasting {k : keys.Keys} (h : Ok x) {out} (e : x.send aes k = .ok (.ok out, x')) : Lasting x' := by
  obtain ⟨b, e1, rfl⟩ := NunatakCores.Prep.Sound.ends_ok (f := id) e
  have big := rounds_lt h.W h.plain
  unfold Party.message at e1
  split at e1
  · cases e1
  rw [if_neg (by rw [h.ready]; simp)] at e1
  obtain ⟨⟨a, y⟩, e2, e3⟩ := NunatakCores.Prep.bind_ok.1 e1
  obtain ⟨al, S⟩ := (prepare_fine h.W h.good).2 _ e2
  dsimp only at al S e3
  cases a with
  | error c => cases e3
  | ok u =>
    dsimp only at e3
    by_cases d : x.done = rounds x.plan
    · simp only [if_pos d] at e3
      obtain ⟨b, e4, e5⟩ := NunatakCores.Prep.bind_ok.1 e3
      obtain ⟨K', mo⟩ := NunatakCores.Prep.Sound.verdict_kept _ e4
      obtain ⟨-, rfl⟩ := Prod.mk.inj (NunatakCores.Prep.pure_ok.1 e5)
      intro _ w _ f o t
      have M := (S rfl).1
      replace f : Free x.plan w := al.1 ▸ K'.1 ▸ f
      replace o : (node x.plan w).ring ≠ .Bit := al.1 ▸ K'.1 ▸ o
      replace t : (node x.plan w).ready.val ≤ x.done := al.1 ▸ al.2.2 ▸ K'.1 ▸ K'.2.2.1 ▸ t
      rw [al.1, al.2.1, al.2.2] at M
      have := read_other f.1 o
      show ((dropped x.plan x.done b.2.mem).points w).There
      rw [dropped_at (by omega)]
      exact mo.points w (M.points h.prepares w f (.inl (by omega)) (by omega))
    · simp only [if_neg d] at e3
      obtain ⟨b, e4, e5⟩ := NunatakCores.Prep.bind_ok.1 e3
      obtain ⟨-, rfl⟩ := Prod.mk.inj (NunatakCores.Prep.pure_ok.1 e5)
      rintro (s | s) <;> cases s
variable (W : Words64)
section
variable [X : seed_engine.Ext] (A : Aes X aes) (L : Aligns X) {k : keys.Keys} (hk : Either k)
include W hk in
theorem start_ok {P : Plan} (R : RunOk P) (F : FlowOk P) (s q) (hq : q.body.val.length < 2 ^ 32) (no : P.parties.outsiders = 0#u32) :
    ∃ o, run.Run.start k s q nothing P = ok o ∧ ∀ a, o = .Ok a →
      ∃ x, Between aes a.1 x ∧ x.plan = P ∧ x.me = k.me.val ∧ x.stage = .Joined ∧ x.done = 0 := by
  obtain ⟨o, e, m⟩ := spec_imp_exists (NunatakCores.Prep.joins W k s q nothing P hk R hq)
  refine ⟨o, e, ?_⟩
  rintro a rfl
  cases h : Batch.start k s q (bytes nothing.val) P with
  | error _ => rw [h] at m; exact m.elim
  | ok y =>
    rw [h] at m
    obtain ⟨E, e1, e2, e3, e4⟩ := start_extra R (x := y.1) (out := y.2) h
    have G := start_good R F (x := y.1) (out := y.2) h
    refine ⟨y.1, ⟨m.1, .start k s q nothing P y.1 y.2 hk R F hq h, E, fun s => (by simp [e3] at s), ?_⟩, e1, e2, e3, e4⟩
    have := G.1.2.2.1
    rw [allTargets, e1, no, Batch.Proof.mem_listed] at this
    simpa [Party.Prepares, e1] using this.2
include W A L hk
theorem take_ok (h : Between aes r x) (b : Slice U8) (wet : x.take aes k (bytes b.val) ≠ .error .dry) :
    ∃ o r₁, run.Run.take r k b = ok (o, r₁) ∧ (o = .Ok () → ∃ y, Sim aes r₁ y ∧ y.plan = x.plan ∧ y.me = x.me ∧
      (∀ u, (x.mem.publics u).There → (y.mem.publics u).There) ∧ (x.stage = .Joined ∧ y.done = 0 ∨ x.stage = .Sent ∧ y.done = x.done + 1)) := by
  have G := reached_good W h.reached
  obtain ⟨nm, gd⟩ := take_fine (aes := aes) (k := k) W G (bytes b.val)
  cases e : x.take aes k (bytes b.val) with
  | error c => cases c <;> contradiction
  | ok a =>
    obtain ⟨⟨o, r₁⟩, e1, m, R⟩ := spec_imp_exists (NunatakCores.Prep.takes W X aes A L r x k b a.1 a.2 G.1.1 h.runs hk e)
    refine ⟨o, r₁, e1, ?_⟩
    rintro rfl
    obtain ⟨c | _, y⟩ := a
    · exact m.elim
    obtain ⟨E, e1, e2, e3, mo, d⟩ := take_extra W G h.extra e
    exact ⟨y, ⟨R, .take x k b _ h.reached hk e, W, gd _ e, E, sized_of (gd _ e).1.1.plain R, e3, by have := h.prepares; unfold Party.Prepares at this ⊢; rwa [e1, e2]⟩,
      e1, e2, mo, d⟩
theorem send_ok (h : Sim aes r x) (wet : x.send aes k ≠ .error .dry) :
    ∃ o r', run.Run.send r k = ok (o, r') ∧ ∀ out, o = .Ok out → ∃ y, Between aes r' y ∧ y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done ∧
      (y.stage = .Sent ∨ y.stage = .Verdict) ∧ ∀ u, (x.mem.publics u).There → (y.mem.publics u).There := by
  obtain ⟨nm, -⟩ := send_fine (aes := aes) (k := k) W h.ok.good
  cases e : x.send aes k with
  | error c => cases c <;> contradiction
  | ok a =>
    obtain ⟨⟨o, r'⟩, e1, m, R⟩ := spec_imp_exists (NunatakCores.Prep.sends W X aes A L r x k a.1 a.2 h.ok.good.1.1 h.runs hk e)
    refine ⟨o, r', e1, ?_⟩
    rintro out rfl
    obtain ⟨c | _, y⟩ := a
    · exact m.elim
    obtain ⟨E, e1, e2, e3, s, mo⟩ := send_extra h.ok e
    exact ⟨y, ⟨R, .send x k _ h.reached hk e, E, send_lasting h.ok e, by have := h.ok.prepares; unfold Party.Prepares at this ⊢; rwa [e1, e2]⟩,
      e1, e2, e3, s, mo⟩
end
include W
theorem stop_ok [seed_engine.Ext] (h : Sim aes r x) : ∃ r', run.Run.stop r = ok r' :=
  (spec_imp_exists (NunatakCores.Prep.finishes W r x h.ok.good.1.1 h.runs).2.1).imp fun _ a => a.1
/-- The state after a pass. -/
structure Past (r : run.Run) (x : Party) : Prop where
  runs : Batch.Runs r x
  good : Good x
  extra : Extra x
  lasting : Lasting x
  passed : x.stage = .Passed
  prepares : x.Prepares
theorem finish_ok [seed_engine.Ext] (h : Between aes r x) (b : Slice U8) : ∃ o r', run.Run.finish r b = ok (o, r') ∧ ∀ d, o = .Ok d → d = r.g ∧
    ∃ y, Past r' y ∧ x.stage = .Verdict ∧ y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done ∧ y.mem.publics = x.mem.publics := by
  have G := reached_good W h.reached
  obtain ⟨⟨o, r'⟩, e1, m, R⟩ := spec_imp_exists ((NunatakCores.Prep.finishes W r x G.1.1 h.runs).2.2 b)
  refine ⟨o, r', e1, ?_⟩
  rintro d rfl
  have G' := finish_good G (bytes b.val)
  cases e : x.finish (bytes b.val) with
  | mk a y =>
  rw [e] at m R G'
  cases a with
  | error _ => exact m.elim
  | ok g =>
    obtain ⟨E, s, s', e1, e2, e3, e4⟩ := finish_extra h.extra e
    have both : g = x.g ∧ ∀ w < x.plan.own_wires.val, y.mem.points w = x.mem.points w := by
      unfold Party.finish Party.ends at e
      dsimp only at e
      split at e
      · rename_i u hu
        obtain ⟨c, rfl⟩ := Prod.mk.inj e
        refine ⟨?_, fun w a => if_neg (Nat.not_le.2 a)⟩
        rw [hu] at c; cases c
        split at hu; · cases hu
        split at hu; · cases hu
        split at hu; · cases hu
        split at hu
        · exact (Except.ok.inj hu).symm
        · cases hu
      · rename_i c hu; rw [hu] at e; cases e
    refine ⟨Aeneas.Std.Array.ext _ _ (bytes_inj.1 (m.trans (both.1.trans h.runs.view.1.symm))), y, ⟨R, G', E, fun _ w a f o t => ?_, s',
      by have := h.prepares; unfold Party.Prepares at this ⊢; rwa [e1, e2]⟩, s, e1, e2, e3, e4⟩
    rw [e1] at a f o t
    rw [both.2 w a]; exact h.lasting (.inl s) w a f o (e3 ▸ t)
/-- A pass that reads what is there does not halt. -/
theorem pass_ok [seed_engine.Ext] (h : Between aes r x) (b : Slice U8) {read : Turn α} {Q : α → Prop}
    (go : ∀ s y, Past s y → x.stage = .Verdict → y.plan = x.plan → y.me = x.me → y.done = x.done → y.mem.publics = x.mem.publics → Finds read s Q) :
    ∃ a, pass read r b = ok (some a) ∧ ∀ v, a = .ok v → v.1 = r.g ∧ Q v.2 := by
  obtain ⟨o, s, e, k⟩ := finish_ok W h b
  cases o with
  | Err c => exact ⟨.error c, by simp [pass, e]; rfl, fun _ e => by cases e⟩
  | Ok d =>
    obtain ⟨rfl, y, p, a, b, c, d, f⟩ := k d rfl
    obtain ⟨v, e1, e2⟩ := go s y p a b c d f
    refine ⟨v.map (r.g, ·), by simp [pass, e, e1]; rfl, fun u hu => ?_⟩
    cases v with
    | error _ => cases hu
    | ok z => cases hu; exact ⟨rfl, e2 z rfl⟩
/-- y follows x by a reply, and by a message. -/
def Took (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ (∀ u, (x.mem.publics u).There → (y.mem.publics u).There) ∧
  (x.stage = .Joined ∧ y.done = 0 ∨ x.stage = .Sent ∧ y.done = x.done + 1)
def Gave (x y : Party) : Prop := y.plan = x.plan ∧ y.me = x.me ∧ y.done = x.done ∧ (y.stage = .Sent ∨ y.stage = .Verdict) ∧
  ∀ u, (x.mem.publics u).There → (y.mem.publics u).There
/-- A round whose turn does not halt. -/
theorem round_ok [X : serac.Ext] (A : Aes inferInstance aes) (L : Aligns inferInstance) {k} (hk : Either k) (h : Between aes r x) (b : Slice U8)
    {turn : Turn Unit} {Q : Party → Prop} (wet : ¬ Dry aes k r b fun r₁ r₂ => turn r₁ = some (.ok (), r₂))
    (go : ∀ s y, Sim aes s y → Took x y → Goes aes turn s y fun _ => Q) :
    ∃ a, round turn r k b = ok (some a) ∧ ∀ out, a.1 = .Ok out → ∃ y z z', Took x y ∧ Later y z ∧ Q z ∧ Gave z z' ∧ Between aes a.2 z' := by
  obtain ⟨o, s, e, m⟩ := take_ok W A L hk h b fun d => wet (.inl ⟨x, h.runs, d⟩)
  cases o with
  | Err c => exact ⟨(.Err c, s), by simp [round, e]; rfl, fun _ e => by cases e⟩
  | Ok _ =>
    obtain ⟨y, S, t⟩ := m rfl
    obtain ⟨c | _, s', z, e1, S', l, q⟩ := go s y S t
    · obtain ⟨u, e2⟩ := stop_ok W S'
      exact ⟨(.Err c, u), by simp [round, e, e1, e2]; exact map_ok' _ _, fun _ e => by cases e⟩
    obtain ⟨o, u, e2, m⟩ := send_ok W A L hk S' fun d => wet (.inr ⟨s, s', z, e, e1, S'.runs, d⟩)
    refine ⟨(o, u), by simp [round, e, e1, e2]; exact map_ok' _ _, fun out ho => ?_⟩
    obtain ⟨z', B, g⟩ := m out ho
    exact ⟨y, z, z', t, l, q () rfl, g, B⟩

end Refine.Serac.Proof.Joined
