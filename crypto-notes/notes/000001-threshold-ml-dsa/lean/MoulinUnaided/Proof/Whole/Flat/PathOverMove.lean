import MoulinUnaided.Proof.Shared.LinkWitKeys
import MoulinUnaided.Proof.Whole.Flat.PathOverRun
open Common Common.Coin MoulinUnaided.Whole.Pairwise.OnHosts
noncomputable section
namespace MoulinUnaided.Whole.DigestLayer.Lines.Even
open Classical Finset MoulinUnaided.Whole.Pairwise MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Nothing)
variable {G : Moulin.Engine.Setup} {It Pad Share Long σ₀ Q α β β' γ γ' ι : Type} {R : Q → Type} {n : ℕ} [Fintype Pad] [Nonempty Pad]
  [Fintype Share] [Nonempty Share] [Fintype Long] [Nonempty Long]

def Begins {O : Type} : Turn G It O → Prop | .start .. => True | _ => False
section
variable {σ : Type} {B : Stack G It Pad Share Long σ R} {A : Codes G It Pad Share Long} {b : Book G It} {v v' : View G It}
theorem note_runs {o N x m} (h : Noting A B b v v' o N x m) : m.1 ≠ .started ∧ m.2.runs = b.runs ∨
    m.1 = .started ∧ ∃ j t name, x = .start j t name ∧ m.2.runs = b.runs ++ [⟨j, t, named B t name, N⟩] := by
  have pad (w) : (b.pad A B w).1 ≠ .started ∧ (b.pad A B w).2.runs = b.runs := by
    rcases pad_cases (A := A) (B := B) (b := b) w with e | ⟨_, _, _, _, _, e⟩ <;> rw [e] <;> exact ⟨nofun, rfl⟩
  cases h with
  | started => exact .inr ⟨rfl, _, _, _, rfl, rfl⟩
  | next c r ns held y d e d' e' ρ n x =>
    rcases next_cases (A := A) (B := B) (c := c) (j := y.seat) n _ x with e | ⟨_, _, _, e⟩ <;> rw [e] <;> exact .inl ⟨nofun, rfl⟩
  | opened | turned => exact .inl (pad _)
  | took _ _ _ _ _ _ _ _ _ e => subst e; exact .inl ⟨nofun, rfl⟩
  | _ => exact .inl ⟨nofun, rfl⟩
theorem aim_run {x a} (hx : ¬ Begins x) (h : b.aim A B v x = some a) :
    a.step ≠ .start ∧ ∃ y ∈ b.runs[a.run]?, y.seat = a.seat ∧ y.task = a.task := by
  cases x with
  | start => exact (hx trivial).elim
  | reply c r ns held =>
    obtain ⟨z, hz, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨?_, _, (of_sees hz).1, rfl, rfl⟩
    dsimp only
    split
    · nofun
    · intro e
      rcases Option.getD_eq_iff.1 e with e | ⟨-, e⟩
      · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
        obtain ⟨_, -, ⟨⟩⟩ := Option.map_eq_some_iff.1 e
      · cases e
  | gate c =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨nofun, _, (of_sees (Option.filter_eq_some_iff.1 hz).1).1, rfl, rfl⟩
  | net r j x =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    refine ⟨?_, _, (of_through hy).2.2.1, (of_through hy).2.2.2.1, rfl⟩
    dsimp only
    rcases Option.filter _ _ with _ | _ <;> nofun
  | relay r j l g last =>
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    have := of_through (Option.filter_eq_some_iff.1 hy).1
    exact ⟨nofun, _, this.2.2.1, this.2.2.2.1, rfl⟩
  | turn c x =>
    obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨nofun, _, (of_through hy).2.2.1, (of_through hy).2.2.2.1, rfl⟩
  | early c l g =>
    obtain ⟨z, hz, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 h
    exact ⟨nofun, _, (of_sees (Option.filter_eq_some_iff.1 hz).1).1, rfl, rfl⟩
  | other => cases h
end
section
variable {I : Type} {Λ : Game I R α} {B : Stack G It Pad Share Long Λ.σ R} {A : Codes G It Pad Share Long} {nb : ℕ}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {z z₁ : Book G It × Λ.σ}
theorem of_pass {x off r} (w : Walk O ((DigestLayer.game A nb Λ B).host (.pass x off) z) (r, z₁)) :
    ∃ v s, Under O Λ.host (ofCoins B.look) z.2 v s ∧ (r.2 = .nothing ∧ z₁ = (z.1, s) ∨ ∃ y o s' v' N, z.1.deed A B nb v off x = some y ∧
      Under O Λ.host (ofCoins (B.act y)) s o s' ∧ Under O Λ.host (ofCoins B.look) s' v' z₁.2 ∧ (r.2, z₁.1) = z.1.note A B v v' o N x) := by
  obtain ⟨v, s, h1, h2⟩ := under_cbind.1 (Carry.walk_game.1 w)
  refine ⟨v, s, h1, ?_⟩
  split at h2
  · obtain ⟨o, s', h3, h4⟩ := under_cbind.1 h2
    obtain ⟨v', s₃, h5, h6⟩ := under_cbind.1 h4
    obtain ⟨N, s₄, h7, h8⟩ := under_cbind.1 h6
    obtain ⟨e, e'⟩ := under_cpure.1 h8
    obtain rfl := Carry.under_unif h7
    exact .inr ⟨_, o, s', v', N, ‹_›, h3, e' ▸ h5, Prod.ext (congrArg (·.1.2) e) (congrArg (·.2) e)⟩
  · obtain ⟨e, e'⟩ := under_cpure.1 h2
    exact .inl ⟨congrArg (·.1.2) e, Prod.ext (congrArg (·.2) e) e'⟩
theorem pass_runs {x off r} (w : Walk O ((DigestLayer.game A nb Λ B).host (.pass x off) z) (r, z₁)) (hx : ¬ Begins x) :
    r.2 ≠ .started ∧ z₁.1.runs = z.1.runs := by
  obtain ⟨v, s, -, ⟨e, rfl⟩ | ⟨y, o, s', v', N, -, -, -, e⟩⟩ := of_pass w
  · exact ⟨e ▸ nofun, rfl⟩
  · rcases note_runs (e ▸ noting (A := A) (B := B) (b := z.1) (v := v) (v' := v') o N x) with h | ⟨-, _, _, _, rfl, -⟩
    exacts [h, (hx trivial).elim]
end
variable {B : Stack G It Pad Share Long σ₀ R} {π : Site B α n} {born : List ℕ}
theorem sim_go {x} (hx : ¬ Begins x) (w) : Sim π born (Coin.call (Pairwise.Low.go x w)) (Coin.call (OnHosts.Low.go (B := π.net) (π.l, x) w))
    fun r r' => r' = (r.1, widen π.l r.2) ∧ r.2 ≠ .started := by
  rintro ⟨m, z, v⟩ a s₁ h
  obtain ⟨r, h1, e⟩ := walk_map.1 (under_ccall.1 h)
  cases e
  obtain ⟨y, h2, e⟩ := under_cmap.1 (show Under _ _ _ _ r.1 r.2 from Carry.of_inside h1)
  have h3 := under_ccall.1 h2
  have a := pass_runs (Λ := π.Λ.at π.l) h3 hx
  have p := pass_up (born := born) h3 (by cases x <;> first | trivial | exact (hx trivial).elim)
  rw [show Stay.births B born x y.2 = born by cases x <;> first | rfl | exact (hx trivial).elim] at p
  exact ⟨a.2, _, Under.call ((OnHosts.Path.walk_inside (Λ := π.Δ) (Under.cmap (·, π.d.pk) (Under.call p))).map _), by rw [e]; exact ⟨rfl, a.1⟩⟩

attribute [local irreducible] Sim
variable (π) (L : List (Started G)) (H : Moulin.Engine.Party G → Host π.N) (P : Finset (Moulin.Engine.Party G))
def sent (c : ℕ) (i : Moulin.Engine.Party G) : ℕ := (L.take c).countP fun y => Keyed y.task y.seat i
structure Alike (c : ℕ) (u : Pairwise.Notes π.N₀ π.T) (u' : OnHosts.Notes π.N π.T) : Prop where
  host : u'.host = π.h
  used : ∀ i ∈ P, u'.used (H i) = sent L c i
  own : ∀ r i, u.own r i = none ∧ u'.own (wide π.l r) i = none ∨ ∃ y ∈ L[r]?, Keyed y.task y.seat i ∧
    ∃ s U, u.own r i = some (.inl s) ∧ u'.own (wide π.l r) i = some (.inl U) ∧ Match π s U
  rid : ∀ r, u'.rid (wide π.l r) = u.rid r
  run : ∀ w j, u'.rings (.inl w, j) = u.rings (.inl w, j)
  record : ∀ no j, u'.rings (.inr (wide π.l no), j) = u.rings (.inr no, j)
  out : ∀ r, wide π.l r ∈ u'.out ↔ r ∈ u.out
variable {π L H P} {c r : ℕ} {u : Pairwise.Notes π.N₀ π.T} {u' : OnHosts.Notes π.N π.T} {j : Moulin.Engine.Party G} {t : Moulin.Engine.Task G}
theorem wide_eq {a b} : wide π.l a = wide π.l b ↔ a = b := ⟨fun e => by rw [← wide_div π.l a, e, wide_div], congrArg _⟩
theorem Alike.key (h : Alike π L H P c u u') (w j i) : u'.key (.inl w) j i = u.key (.inl w) j i := by
  rw [OnHosts.Notes.key, h.run, Pairwise.Notes.key]
theorem Alike.later (h : Alike π L H P c u u') (a b f g w j i) : (u'.keep (.inr a) f).key (.inl w) j i = (u.keep (.inr b) g).key (.inl w) j i := by
  simp [OnHosts.Notes.key, Pairwise.Notes.key, OnHosts.Notes.keep, Pairwise.Notes.keep, h.run]
theorem eval_at {a a'} (e : a' = a) (x) : Sim π born (Pairwise.svc (.eval a x)) (OnHosts.svc (.eval a' x)) Eq := by
  subst e; exact sim_eval _ x
theorem Alike.keep (h : Alike π L H P c u u') (no) {new new'} (e : ∀ i, new' i = new i) :
    Alike π L H P c (u.keep (.inr no) new) (u'.keep (.inr (wide π.l no)) new') :=
  { h with
    run := fun w j => by simp [OnHosts.Notes.keep, Pairwise.Notes.keep, h.run]
    record := fun no' j => by simp [OnHosts.Notes.keep, Pairwise.Notes.keep, h.record, wide_eq, e] }
theorem Alike.first (h : Alike π L H P c u u') (w new) : Alike π L H P c { u.keep (.inl w) new with rid := Function.update u.rid r w }
    { u'.keep (.inl w) new with rid := Function.update u'.rid (wide π.l r) w } :=
  { h with
    rid := fun r' => by simp [Function.update_apply, wide_eq, h.rid]
    run := fun w j => by simp [OnHosts.Notes.keep, Pairwise.Notes.keep, h.run]
    record := fun no' j => by simp [OnHosts.Notes.keep, Pairwise.Notes.keep, h.record] }
theorem Alike.drop (h : Alike π L H P c u u') : Alike π L H P c { u with out := r :: u.out } { u' with out := wide π.l r :: u'.out } :=
  { h with out := fun r' => by simp [wide_eq, h.out] }
theorem senders_apart (x : Fin (n + 1)) : senders (apart x t) = senders t := by
  funext e; rcases e with (_ | _ | _ | _ | _) | e <;> try cases e
  all_goals simp only [senders, Moulin.Engine.Echo.senders, apart_old, apart_new]
theorem testers_apart (x : Fin (n + 1)) : testers (apart x t) = testers t := by
  funext e; rcases e with (_ | _ | _ | _ | _) | e <;> try cases e
  all_goals simp only [testers, apart_old, apart_new]
theorem keyed_apart (x : Fin (n + 1)) : Keyed (apart x t) = Keyed t := by
  funext j i; simp only [Keyed, apart_old, apart_new]
theorem opened_apart (x : Fin (n + 1)) (e : Given G) (m) : e.opened m (apart x t) = e.opened m t := by
  funext j i; simp only [Given.opened, apart_old, apart_new]
theorem record_apart : π.net.record (apart π.l t) = (π.net₀.record t).map (wide π.l) := by
  obtain ⟨_ | _ | _⟩ := t <;> simp only [Net.record, apart, Option.map_some, Option.map_none, wide_line, wide_div]
variable (π L H P c) in
def Ends {δ : Type} (y : δ × Pairwise.Notes π.N₀ π.T) (y' : δ × OnHosts.Notes π.N π.T) : Prop := y'.1 = y.1 ∧ Alike π L H P c y.2 y'.2
variable (h : Alike π L H P c u u')
include h
theorem sim_adds (x st e o) {done} (hd : done ≠ .started) : Sim π born (Pairwise.adds π.K true (π.dr.table · |>.1) x ⟨r, j, t, st⟩ e u o done)
    (OnHosts.adds (B := π.net) π.K true (π.d.table · |>.1) (π.l, x) ⟨wide π.l r, j, apart π.l t, st⟩ e u' o (widen π.l done))
    (Ends π L H P c) := by
  rcases e : u.rid r with _ | rid <;> have e' := (h.rid r).trans e <;> rcases done with _ | _ | _ | _ | _ <;>
    simp only [Pairwise.adds, OnHosts.adds, widen, e, e', apart_old, apart_new, testers_apart, h.run, if_true, not_true, if_false] <;>
    first | exact .pure ⟨rfl, h⟩ | exact (hd rfl).elim | skip
  · refine .next (sim_family fun i => .ite (eval_at (h.key ..) _) (.same _)) fun _ => .next (sim_family fun i => .ite ?_ (.same _))
      fun _ => .pure ⟨rfl, h⟩
    exact .next (sim_sealed ..) fun _ => .next (eval_at (h.key ..) _) fun _ => .same _
  · refine .next (sim_pairs fun a b => ?_) fun _ => .next (sim_refit ..) fun _ => .pure ⟨rfl, by dsimp only; apply h.keep; intro; rfl⟩
    exact .next (eval_at (h.later ..) _) fun _ => .next (eval_at (h.later ..) _) fun _ => .same _
  · exact .next (sim_pairs fun a b => eval_at (h.key ..) _) fun _ => .next (sim_refit ..) fun _ => .pure ⟨rfl, h⟩
theorem sim_moves {x} (hx : ¬ Begins x) {st} (hs : st ≠ .start) (e) (hy : ∃ y ∈ L[r]?, y.seat = j ∧ y.task = t) :
    Sim π born (Pairwise.moves π.K true (π.dr.pk ∘ π.N₀.host) (π.dr.table · |>.1) x ⟨r, j, t, st⟩ e u)
    (OnHosts.moves (B := π.net) π.K true π.d.pk (π.d.table · |>.1) (π.l, x) ⟨wide π.l r, j, apart π.l t, st⟩ e u')
    (Ends π L H P c) := by
  have go (st w) : Sim π born (Coin.call (Pairwise.Low.go x w) >>= fun y => Pairwise.adds π.K true (π.dr.table · |>.1) x ⟨r, j, t, st⟩ e u y.1 y.2)
      (Coin.call (OnHosts.Low.go (B := π.net) (π.l, x) w) >>= fun y =>
        OnHosts.adds (B := π.net) π.K true (π.d.table · |>.1) (π.l, x) ⟨wide π.l r, j, apart π.l t, st⟩ e u' y.1 y.2) (Ends π L H P c) :=
    (sim_go hx w).bind fun _ _ q => q.1 ▸ sim_adds h x st e _ q.2
  rcases st with _ | ⟨rid, label⟩ | ⟨m, d, y⟩ | _
  · exact (hs rfl).elim
  · simp only [Pairwise.moves, OnHosts.moves, keyed_apart]
    refine .ite (.pure ⟨rfl, h.drop⟩) ((sim_go hx 0).bind ?_)
    rintro ⟨o, done⟩ _ ⟨rfl, q⟩
    rcases done with _ | _ | ⟨m, d, y⟩ | _ | _ <;> simp only [widen, Bool.false_eq_true, not_false_eq_true, if_true, not_true, if_false] <;>
      first | exact .pure ⟨rfl, h⟩ | skip
    refine .next (sim_family fun i => ?_) fun _ => sim_adds (h.first _ _) x _ e o q
    obtain ⟨y, hy, rfl, rfl⟩ := hy
    rcases h.own r i with ⟨a, a'⟩ | ⟨y', hy', k, s, U, a, a', M⟩
    · rw [a, a', ite_self, record_apart]
      rcases π.net₀.record y.task with _ | no
      · exact .same _
      · exact .pure (by rw [Option.map_some, Option.elim_some, Option.elim_some, OnHosts.Notes.key, h.record, Pairwise.Notes.key])
    · cases Option.mem_unique hy hy'
      rw [a, a', if_pos k]
      exact sim_pair M ..
  · rcases e : u.rid r with _ | rid <;> have e' := (h.rid r).trans e <;>
      simp only [Pairwise.moves, OnHosts.moves, e, e', apart_old, apart_new, senders_apart, opened_apart, if_true]
    · exact .pure ⟨rfl, h⟩
    refine .next (sim_all (fun i => ?_) _) fun _ => .ite (.pure ⟨rfl, h.drop⟩) (.next (sim_family fun i => .ite
      (.next (sim_logged ..) fun _ => .ite sim_lose (.same _)) (.same _)) fun _ => .ite (.next (sim_pairs fun a b => ?_) fun _ => ?_) ?_)
    · rw [h.key]; exact sim_test ..
    · rw [h.key, h.key]; exact sim_agree ..
    all_goals exact .next (sim_family fun i => .ite (.next (eval_at (h.key ..) _) fun _ => .next (sim_sealed ..) fun _ => .same _)
      (.same _)) fun _ => go ..
  · exact go ..
end MoulinUnaided.Whole.DigestLayer.Lines.Even
