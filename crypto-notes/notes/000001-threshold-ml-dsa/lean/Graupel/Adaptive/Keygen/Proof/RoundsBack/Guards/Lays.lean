import Graupel.Adaptive.Keygen.Proof.RoundsBack.Guards.LaysStore
import Graupel.Adaptive.Keygen.Proof.NetBack.Ratio
/-! # Part (b) on real messages: the real parts give the game of the real code -/
noncomputable section
namespace Graupel.Adaptive.Keygen.RoundsBack.Guard
open Classical Finset Function Common Common.Threshold
open Common.Channels (Cp Only)
open Common.Hop (leaves_bind leaves_true leaves_map)
open Graupel.Keygen.Whole (Padded Public Halves honest follows)
open Graupel.Keygen.Links (Tools Seat Order Message among)
open Graupel.Keygen.Links.Counts (Weighs Rates step_none step_some step_moves)
open Wire (Spare Vault Store Notes note)
open Wire.Guard (sent stopped)
open Wire.Laying (vows only_each rated once step_other step_free)
open Back.Gather (Low inCell)
variable {Λ : Tools} {T N : ℕ} {h : Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E} {U : Back.Under T N F} {P : Public}
  {d : Keygen.Whole.Drawn} {b : Halves} {o : Padded} {e : Spare} {y : Tapes}
namespace Laying

/-! ## A step -/
theorem step_keeps (s : Seat Λ) (a : Order Λ) :
    Leaves (fun r => r.2.2.held = s.held ∧ (r.2.1.isSome → r.1.isSome ∧ r.2.2.round = 32)) (s.step T N loads a) := by
  have speak (b : Seat Λ) (ι) : Leaves (fun y => y.2.held = b.held) (b.speak T N ι) := by
    unfold Seat.speak; dsimp only; split <;> (try split_ifs) <;>
      repeat first | exact rfl | refine leaves_bind (leaves_true _) fun _ _ => ?_
  cases a with
  | begin name past names keys =>
    unfold Seat.step; dsimp only; split_ifs
    · exact ⟨rfl, nofun⟩
    all_goals
      exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => leaves_bind (speak ..) fun _ u => ⟨u, nofun⟩
  | reply p sealed tags =>
    rcases q : s.view.take s.round ((p.cut N).reply 0 0 0 0 0) with _ | next
    · rw [step_none _ _ q]; exact ⟨rfl, nofun⟩
    rw [step_some _ _ q]
    refine leaves_bind (leaves_true _) fun ok _ => ?_
    split_ifs
    on_goal 3 => exact ⟨rfl, nofun⟩
    all_goals
      refine leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => ?_
      unfold Keygen.Links.Counts.finish; dsimp only; split_ifs
      exacts [leaves_map _ fun _ => ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩, leaves_bind (speak ..) fun _ u => ⟨u, nofun⟩, ⟨rfl, nofun⟩]
theorem exacted_keeps (f) (s : Seat Λ) (m) : let g := exacted T f s m
    g.1.round = s.round ∧ g.1.hist = s.hist ∧ g.1.view = s.view ∧ g.1.me = s.me ∧ (s.round = 32 → g = (s, m)) := by
  unfold exacted; dsimp only; split_ifs with a b c
  exacts [⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩, ⟨rfl, rfl, rfl, rfl, fun q => by omega⟩, ⟨rfl, rfl, rfl, rfl, fun q => by omega⟩,
    ⟨rfl, rfl, rfl, rfl, fun _ => rfl⟩]

/-! ## The state with no commitment of h -/
variable (h) in
def shorn (k : Wire.Desk Λ) : Wire.Desk Λ := { k with vault := plainly (Wire.Laying.bare h k.vault.store) }
theorem only_among {β : Type} [Zero β] {p : Party → Prop} {f : Party → Lower Λ T N F β} (a : ∀ j, Only (Mild h) (f j)) :
    Only (Mild h) (among p f) := only_each fun j => by split_ifs; exacts [a j, trivial]
/-- The first store names the same change on both sides. -/
def named (k : Wire.Desk Λ) (i : Party) (p : Secrets) : Lower Λ T N F Unit := do
  let keys ← k.keys N 0 e (relay T N F P)
  changing d b k i p (← spread T N (relay T N F P) k (fun _ => True) (shares k i)) keys
theorem named_shorn {k : Wire.Desk Λ} (safe : h ∉ k.fallen) (plain : k.vault = plainly k.vault.store) (own : h ∉ k.vault.store.2 h) (i p) :
    named (T := T) (N := N) (F := F) (P := P) (d := d) (b := b) (e := e) (shorn h k) i p = named (P := P) (d := d) (b := b) (e := e) k i p ∧
      Only (Mild h) (named (T := T) (N := N) (F := F) (P := P) (d := d) (b := b) (e := e) k i p) := by
  have one (i j z) : Prod.fst <$> (shorn h k).vault.real N (relay T N F P) k.fallen (.inr (.point i j true z)) =
      Prod.fst <$> k.vault.real N (relay T N F P) k.fallen (.inr (.point i j true z)) := by
    have := congrArg (Prod.fst <$> ·) (real_bare (T := T) (N := N) (F := F) (P := P) safe (x := .inr (.point i j true z)) trivial own).1
    simp only [Functor.map_map] at this
    rw [plain]; exact this
  refine ⟨?_, Only.bind (.map _ (only_each fun i => only_among fun j => .map _ ?_)) fun _ =>
    Only.bind (.map _ (only_among fun i => .map _ (only_among fun j => .map _ (only_real _ (x := .inr (.point ..)) trivial _)))) fun _ => only_lower _⟩
  · have keys : (shorn h k).keys N 0 e (relay T N F P) = k.keys N 0 e (relay T N F P) := by
      unfold Wire.Desk.keys
      refine congrArg (_ <$> each 128 ·) (funext fun i => congrArg (among _) (funext fun j => ?_))
      rw [Wire.guarded, Wire.guarded]
      show Prod.fst <$> (ite (j ∈ k.fallen) _ _) = _
      split_ifs <;> rfl
    have rest : spread T N (relay T N F P) (shorn h k) (fun _ => True) (shares (shorn h k) i) =
        spread T N (relay T N F P) k (fun _ => True) (shares k i) := by
      unfold spread
      exact congrArg (_ <$> among _ ·) (funext fun i => congrArg (_ <$> among _ ·) (funext fun j => one ..))
    rw [named, named, keys, rest]; rfl
  · rw [Wire.guarded]; split_ifs
    exacts [⟨trivial, fun _ => trivial⟩, trivial]

/-! ## One call -/
variable (h) in
structure Linked (a : Stage Λ × Tables Λ U) (c : Laid Λ × Ground Λ U) : Prop where
  move : a.1.move = none
  desk : c.1.2 = shorn h a.1.desk
  stores : Stores h a.1.desk.vault a.2 (Wire.Laying.bare h a.1.desk.vault.store) c.2
  safe : h ∉ a.1.desk.fallen
  me : ∀ i, (a.1.desk.seats i).me = i
  waits : a.1.desk.named = false → (a.1.desk.seats h).round = 21
  vowed : a.1.desk.vault.store.1.vowed h ≠ none → (a.1.desk.seats h).round = 0 ∨ 30 ≤ (a.1.desk.seats h).round
theorem Stores.kept {V : Vault Λ} {t t' : Tables Λ U} {w u u'} (s : Stores h V t w u) (k : Kept h t u t' u') : Stores h V t' w u' :=
  ⟨s.1, s.2.1, k.1, s.2.2.2.1.kept rfl k, s.2.2.2.2⟩
/-- The results of one call. -/
def Alike {α : Type} (r : (α × Stage Λ) × Tables Λ U) (r' : (α × Laid Λ) × Ground Λ U) : Prop :=
  r.1.1 = r'.1.1 ∧ Linked h (r.1.2, r.2) (r'.1.2, r'.2)
theorem only_primed (k : Wire.Desk Λ) (i a) : Only (Mild h) (primed y k i a : Lower Λ T N F Unit) := by
  have two : (2 : ℕ) ≠ 3 := by decide
  rcases a with _ | ⟨p, _, _⟩
  · rw [primed]; split_ifs; exacts [⟨two, fun _ => trivial⟩, trivial]
  cases p <;> try trivial
  rw [primed]; split_ifs; exacts [⟨two, fun _ => trivial⟩, trivial]
theorem order_cp (i a) {k : Wire.Desk Λ} {ρ B} {t : Tables Λ U} {u} (c : Linked h (⟨k, ρ, none⟩, t) ((B, shorn h k), u)) :
    Cp (Alike (h := h)) (lawWith (sheets U) (owned h loads P d b o e y (.inl (.order i a)) ⟨k, ρ, none⟩) t)
      (lawWith (reals U) (laid h loads P d b o e y (.inl (.order i a)) (B, shorn h k)) u) := by
  obtain ⟨-, -, st, safe, me, waits, vowed⟩ := id c
  dsimp only at st safe me waits vowed
  rw [owned, laid]
  show Cp _ (lawWith _ (ite (i ∉ honest N k.fallen) _ _) _) (lawWith _ (ite (i ∉ honest N k.fallen) _ _) _)
  split_ifs with hi
  swap
  · exact Coupled.pure ⟨rfl, c⟩
  rw [ordered]
  refine (code_cp (only_primed k i a) st.2.2.1).seq ?_
  rintro ⟨_, t₁⟩ ⟨_, u₁⟩ ⟨-, kept⟩
  have st₁ := st.kept kept
  have still : ({ k.seats i with held := (k.seats i).held + if i = h then (none : Option Keygen.Whole.Held).getD 0 else 0 } : Seat Λ) = k.seats i := by
    rw [Option.getD_none, ite_self, add_zero]
  dsimp only
  rw [still]
  clear still
  have few : ∃ m ≤ 1, Weighs (vows h) ((k.seats i).step T N loads a) m ∧ (m = 1 → i = h ∧ (k.seats i).round = 29) := by
    by_cases q : i = h ∧ (k.seats i).round = 29
    · exact ⟨1, le_rfl, (rated ..).step (k := 1) (by simp [Rates.Fits, once]) a, fun _ => q⟩
    · exact ⟨0, zero_le_one, (not_and_or.1 q).elim (fun q => step_other _ (by rwa [me]) a) fun q => step_free _ q a, nofun⟩
  obtain ⟨m, one, few, at29⟩ := few
  rcases step_moves (T := T) (N := N) (loads := loads) (k.seats i) a with q | ⟨low, q⟩
  · rw [show (shorn h k).seats i = k.seats i from rfl, q, serve_pure, serve_pure, pure_bind, pure_bind, endL, if_neg (by simp), if_neg (by simp)]
    refine Coupled.pure ⟨rfl, rfl, rfl, st₁, safe, ?_, ?_, ?_⟩ <;> dsimp only <;> rw [update_eq_self]
    exacts [me, waits, vowed]
  refine ((steps_cp safe few one st₁ fun e => by_contra fun v => ?_).left
    (lawWith_leaves (Plays.leaves_serve _ (leaves_and q (step_keeps _ a)) k.vault) t₁)).seq ?_
  · obtain ⟨rfl, r⟩ := at29 e
    have := vowed v; omega
  rintro ⟨⟨⟨x, p, s⟩, V⟩, t₂⟩ ⟨⟨_, w⟩, u₂⟩ ⟨⟨rfl, st₂, same⟩, ⟨s₁, s₂⟩, held, last⟩
  dsimp only at st₂ same s₁ s₂ held last ⊢
  obtain rfl := st₂.2.1
  have after {k' : Wire.Desk Λ} {s' : Seat Λ} {ρ' B'} {t' : Tables Λ U} {u'} (a₁ : k'.seats = update k.seats i s') (a₂ : k'.vault = V)
      (a₃ : k'.fallen = k.fallen) (a₄ : k'.named = k.named) (a₅ : s'.me = i) (a₆ : s'.round = 0 ∨ s'.round = (k.seats i).round + 1)
      (st' : Stores h V t' (Wire.Laying.bare h V.store) u') : Linked h (⟨k', ρ', none⟩, t') ((B', shorn h k'), u') := by
    refine ⟨rfl, rfl, a₂ ▸ st', a₃ ▸ safe, fun j => ?_, fun n => ?_, fun v => ?_⟩ <;> dsimp only <;> rw [a₁]
    · rcases eq_or_ne j i with rfl | ne
      exacts [by rw [update_self, a₅], by rw [update_of_ne ne, me]]
    · have := waits (a₄ ▸ n)
      rwa [update_of_ne (by rintro rfl; omega)]
    · dsimp only at v
      rw [a₂] at v
      rcases eq_or_ne h i with rfl | ne
      · rw [update_self]
        by_cases z : m = 0
        · have := vowed (same z ▸ v); omega
        · have := (at29 (by omega)).2; omega
      · rw [update_of_ne ne]
        exact vowed (same (by_contra fun z => ne (at29 (by omega)).1.symm) ▸ v)
  rw [show ({ s with held := (k.seats i).held } : Seat Λ) = s by rw [← held], endL]
  show Cp _ (lawWith _ (ite (x.isSome ∧ ¬ Echoed N { k with vault := V } i a s) _ _) _)
    (lawWith _ (ite (x.isSome ∧ ¬ Echoed N { k with vault := V } i a s) _ _) _)
  by_cases g : x.isSome ∧ ¬ Echoed N { k with vault := V } i a s
  · rw [if_pos g, if_pos g]; exact Coupled.pure ⟨rfl, after (k' := stopped k i V) rfl rfl rfl rfl (me i) (.inl rfl) st₂⟩
  rw [if_neg g, if_neg g]
  have mine := s₁.trans (me i)
  rcases x with _ | x <;> rcases p with _ | p
  · exact Coupled.pure ⟨rfl, after (k' := { k with seats := update k.seats i s, vault := V }) rfl rfl rfl rfl mine s₂ st₂⟩
  · exact nomatch (last rfl).1
  · obtain ⟨g₁, g₂, g₃, g₄, -⟩ := exacted_keeps (T := T) (y i).1 s x
    refine Coupled.pure ⟨rfl, ?_⟩
    have := after (k' := sent k i (exacted T (y i).1 s x).1 V) (ρ' := update ρ i (update (ρ i) s.round (s.hist, s.view))) (B' := B)
      rfl rfl rfl rfl (g₄.trans mine) (g₁ ▸ s₂) st₂
    simp only [Option.elim_some, Option.isSome_some, if_true, update_idem]
    simp only [sent, g₁, g₂, g₃] at this ⊢
    exact this
  have g₅ := (exacted_keeps (T := T) (y i).1 s x).2.2.2.2 (last rfl).2
  rcases hd : k.handle with _ | z
  · simp only [Option.filter_some, Option.isNone_none, if_true, Option.elim_some, Option.isSome_some]
    rw [show (shorn h k).handle = none from hd, if_neg (by simp)]
    obtain ⟨n₁, n₂⟩ := named_shorn (T := T) (N := N) (F := F) (P := P) (d := d) (b := b) (e := e) safe st.1 st.2.2.2.2 i p
    unfold named at n₁
    rw [n₁]
    have := (code_cp n₂ st₂.2.2.1).seq (f := fun _ => pure (some x, (⟨{ sent k i s V with handle := p.handle },
      update ρ i (update (ρ i) s.round (s.hist, s.view)), none⟩ : Stage Λ))) (f' := fun _ => pure (some x, some (B.getD k.fallen),
        shorn h { sent k i s V with handle := p.handle })) (Rel' := Alike (h := h))
      fun r r' c => Coupled.pure ⟨rfl, after (k' := { sent k i s V with handle := p.handle }) rfl rfl rfl rfl mine s₂ (st₂.kept c.2)⟩
    unfold named at this
    simp only [LawfulMonad.bind_assoc] at this
    exact this
  · simp only [Option.filter_some, Option.isNone_some, Bool.false_eq_true, if_false, Option.elim_none, Option.elim_some, g₅, update_idem,
      Option.isSome_some, if_true]
    rw [show (shorn h k).handle = some z from hd, if_pos (Option.isSome_some ..)]
    have := after (k' := sent k i s V) (ρ' := update ρ i (update (ρ i) s.round (s.hist, s.view))) (B' := B) rfl rfl rfl rfl mine s₂ st₂
    refine Coupled.pure ⟨rfl, ?_⟩
    simp only [sent, shorn, hd] at this ⊢
    exact this
/-- A call that both sides answer by one program p, with the results f and f'. -/
theorem same_cp {α β : Type} {p : Lower Λ T N F β} (m : Only (Mild h) p) {f : β → α × Stage Λ} {f' : β → α × Laid Λ} {V : Vault Λ}
    {t : Tables Λ U} {w u} (st : Stores h V t w u)
    (c : ∀ z (t' : Tables Λ U) u', Stores h V t' w u' → Alike (h := h) (f z, t') (f' z, u')) :
    Cp (Alike (h := h)) (lawWith (sheets U) (f <$> p) t) (lawWith (reals U) (f' <$> p.via down) u) := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((code_cp m st.2.2.1).imp fun r r' a => a.1 ▸ c r.1 _ _ (st.kept a.2))
theorem only_shows (k : Wire.Desk Λ) (j x z K) : Only (Mild h) (k.shows T N 0 e j x z K : Lower Λ T N F Unit) := by
  have two : (2 : ℕ) ≠ 3 := by decide
  unfold Wire.Desk.shows
  dsimp only
  have put {z u} (n : Mild (T := T) (N := N) (F := F) h (.inr (.write z u))) : Only (Mild h) (note (.write z u) : Lower Λ T N F Unit) :=
    ⟨n, fun _ => trivial⟩
  split_ifs <;> repeat' first
    | exact put two
    | exact Only.pure _
    | refine Only.bind (put two) fun _ => ?_
    | refine Only.bind (Only.pure _) fun _ => ?_
    | refine Only.bind (only_each fun i => by split_ifs; exacts [put two, trivial]) fun _ => ?_
theorem ite_ind {α : Type} {P : α → Prop} {c : Prop} {_ : Decidable c} {x z : α} (a : c → P x) (b : ¬ c → P z) : P (ite c x z) := by
  split_ifs with q; exacts [a q, b q]
theorem linked_call (x : Asked Λ T N F) (a : Stage Λ × Tables Λ U) (c) (l : Linked h a c) :
    Cp (Alike (h := h)) (lawWith (sheets U) (owned h loads P d b o e y x a.1) a.2) (lawWith (reals U) (laid h loads P d b o e y x c.1) c.2) := by
  obtain ⟨⟨k, ρ, _⟩, t⟩ := a
  obtain ⟨⟨B, _⟩, u⟩ := c
  obtain ⟨rfl, rfl, st, safe, me, waits, vowed⟩ := id l
  dsimp only at st safe me waits vowed ⊢
  have keep {ρ'} {t' : Tables Λ U} {u'} (st : Stores h k.vault t' (Wire.Laying.bare h k.vault.store) u') : Linked h (⟨k, ρ', none⟩, t') ((B, shorn h k), u') :=
    ⟨rfl, rfl, st, safe, me, waits, vowed⟩
  rcases x with (x | z | z | ⟨i, a⟩ | j | z | ⟨j, x⟩) | σ
  · simp only [owned, laid, acting, via_map, Functor.map_map]
    refine same_cp ?_ st fun _ _ _ s => ⟨rfl, keep s⟩
    split_ifs; exacts [only_lower _, trivial]
  · simp only [owned, laid, acting, via_map, Functor.map_map]
    exact same_cp (only_lower _) st fun _ _ _ s => ⟨rfl, keep s⟩
  · simp only [owned, laid, acting, via_map, Functor.map_map]
    exact same_cp (p := note (.read (.inl z))) ⟨trivial, fun _ => trivial⟩ st fun _ _ _ s => ⟨rfl, keep s⟩
  · exact order_cp i a l
  · simp only [owned, laid, acting]
    by_cases q : j = h
    · rw [if_pos q, if_pos q]; exact Coupled.pure ⟨rfl, keep st⟩
    rw [if_neg q, if_neg q]
    by_cases far : N ≤ j.val
    · rw [if_pos far, if_pos far]; exact Coupled.pure ⟨rfl, keep st⟩
    rw [if_neg far, if_neg far, _root_.map_bind, _root_.map_bind, via_bind, _root_.map_bind]
    refine (code_cp (only_lower _) st.2.2.1).seq ?_
    rintro ⟨_ | g, t₁⟩ ⟨_, u₁⟩ ⟨rfl, kept⟩
    · exact Coupled.pure ⟨rfl, keep (st.kept kept)⟩
    have none (k : Wire.Desk Λ) : (Stage.handing N o ⟨k, fun _ _ => none, none⟩ j : Lower Λ T N F Unit) = pure () := by
      unfold Stage.handing; dsimp only; split_ifs <;> rfl
    simp only [Option.elim_some, none, pure_bind, bind_pure_comp, Functor.map_map, via_map]
    exact same_cp (only_shows k ..) (st.kept kept) fun _ _ _ s => ⟨rfl, rfl, rfl, s, fun m => (mem_insert.1 m).elim (Ne.symm q) safe, me, waits, vowed⟩
  · simp only [owned, laid, acting]
    show Cp _ (lawWith _ (ite (Wire.Shown k.fallen z) _ _) _) (lawWith _ (_ <$> Prog.via _ (ite (Wire.Shown k.fallen z) _ _)) _)
    split_ifs with sh
    swap
    · exact Coupled.pure ⟨rfl, keep st⟩
    rw [via_map, Functor.map_map]
    refine same_cp (p := note (.read (.inr z))) ⟨?_, fun _ => trivial⟩ st fun _ _ _ s => ⟨rfl, keep s⟩
    rcases z with z | z
    · exact (by decide : (2 : ℕ) ≠ 3)
    cases z
    case opening _ i _ _ => exact (if_neg fun e : i = h => safe (e ▸ sh)).trans_ne (by decide)
    all_goals exact (by decide : (2 : ℕ) ≠ 3)
  · have one (f : Seat Λ → Prop) (i) (a : f (k.seats i)) (c : i = j → j ≠ h → f { k.seats j with held := x, round := 22 }) :
        f (Wire.seated N h false k.fallen k.seats j x i) := by
      unfold Wire.seated
      refine ite_ind (P := fun s : Party → Seat Λ => f (s i)) (fun q => ?_) fun _ => a
      rw [update_apply]; split_ifs with m; exacts [c m q.2.2.1, a]
    exact Coupled.pure ⟨rfl, rfl, rfl, st, safe, fun i => one (·.me = i) i (me i) fun c _ => c ▸ me j,
      fun n => one (·.round = 21) h (waits n) fun c m => (m c.symm).elim,
      fun v => one (fun s => s.round = 0 ∨ 30 ≤ s.round) h (vowed v) fun c m => (m c.symm).elim⟩
  · rcases n : k.named with _ | _
    · refine Coupled.pure ⟨rfl, ?_⟩
      simp only [show (shorn h k).named = false from n, n, Bool.false_eq_true, if_false]
      refine ⟨rfl, rfl, st, safe, fun i => ?_, nofun, fun v => ?_⟩
      · dsimp only; rw [update_apply]; split_ifs with c; exacts [c ▸ me h, me i]
      · have := vowed v; have := waits n; omega
    · refine Coupled.pure ⟨rfl, ?_⟩
      simp only [show (shorn h k).named = true from n, n, if_true]
      exact keep st
end Laying
theorem lays : Lays := fun Λ T N h loads E F U P d b o y l _ _ _ _ e Y => by
  have run := Cp.run (G := fun _ => True) (I := Laying.Linked h) (h := under (sheets U) (owned h loads P d b o e y))
    (h' := under (parts U true none) (laid h loads P d b o e y)) (fun x s t _ i => Coupled.map (Laying.linked_call x s t i)) (Only.all Y)
    (s := (⟨.start Λ, fun _ _ => none, none⟩, fun _ => none, l)) (t := ((none, .start Λ), first U l))
    ⟨rfl, ?_, ⟨rfl, rfl, ⟨rfl, fun _ => rfl, fun _ _ => rfl⟩, .inl ⟨rfl, rfl, fun _ _ => rfl⟩, notMem_empty h⟩, notMem_empty h, fun _ => rfl,
      fun _ => rfl, fun v => (v rfl).elim⟩
  · have := NetBack.flip run (fun r => inCell h U r.1 r.2.1.2.fallen r.2.2.1.2) (fun r => inCell h U r.1 r.2.1.desk.fallen r.2.2.2.2)
      (fun _ => mul_le_one' (ind_le_one _) (U.le_one ..)) fun r r' a => by rw [a.1, a.2.desk, a.2.stores.2.2.1.low]; rfl
    rwa [one_mul, add_zero] at this
  · simp only [Laying.shorn, Wire.Laying.bare, Wire.Desk.start, update_eq_self_iff.2 rfl]
end Graupel.Adaptive.Keygen.RoundsBack.Guard
