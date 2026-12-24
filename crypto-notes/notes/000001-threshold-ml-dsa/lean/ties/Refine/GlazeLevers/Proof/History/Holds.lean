import Refine.GlazeLevers.Proof.History.Once
import Refine.GlazeJoined.Proof.Rules.Gates
/-! # What the history holds for a block in each phase -/
noncomputable section
namespace Refine.GlazeLevers.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting_levers Classical
open GlazeLasting hiding Loaded IsLoaded IsWrite Store
open GlazeSamples (Loaded IsLoaded IsWrite Load.Laws Beside.Laws)
open GlazeSamples.Pool (nodeOf rowOf)
open glaze_lasting.error (Abort)
open GlazeLasting.Sign (Taken Run Premises Trace named readCall keep after orElse)
open GlazeLasting.Sign.Rules (sure_ok draw_ok pure_ok throw_ok need_ok orElse_ok test_ok keep_ok keep_error after_cases padded ran_some some_ran)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)
open GlazeJoined.Rules (grows cut_flat unpackF_packF hashes)

variable (C : Check.Fns) (O : GlazeSamples.Prover.Fns) (Γ : Setting) (κ : Key) (r : Pool.Run) (b : ℕ)
/-- The reply to Commit holds the padded cells of the nonces whose first parts are y. -/
def Drew (y : List (List R)) (seed out : Bytes) : Prop := ∀ k < Γ.per, ∃ z f i, ∃ x ∈ κ.nonce z f i, y[k]! = x.1.y.take Γ.l ∧
  (cut Γ.cb Γ.per (out.drop 64))[k]! = padded Γ (context r.sid κ.id b) seed k x.1.cells
abbrev Aside := Loaded × Option sign.Pool
def calls (t : Trace) (m u u' : Bytes) (z z' z'' : Aside) (n : ℕ) : List Event :=
  [(Call.commit m u, Except.ok (Out.send t.committed), z), (.reveal t.reveal κ.group κ.set t.M, .ok (.send t.seed), z'),
    (.score t.score u', .ok (.send t.scored), z'')].take n
def Had (h : List Event) (t : Trace) (n : ℕ) : Prop :=
  ∃ m u u' z z' z'', (calls κ t m u u' z z' z'' n).Sublist h ∧ ∀ x ∈ [m, t.reveal, t.score].take n, named x = b
def Binds (t : Trace) (d : Bound) : Prop :=
  ∃ toss ∈ r.toss, d = ⟨t.reveal.drop 12, Strings.content cshake r.sid toss b r.ask.set (Γ.mu t.M) (t.reveal.drop 12), Γ.mu t.M⟩
def Earned (h : List Event) (c : Called) : Prop := ∃ t : Trace, Traced κ b t h ∧ Earns Γ κ r b t c
def Holds (h : List Event) : Phase → Prop
  | .committed x seed => ∃ t : Trace, Had κ b h t 1 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed
  | .bound x seed d => ∃ t : Trace, Had κ b h t 2 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed ∧ Binds Γ r b t d
  | .scored x seed d sc => ∃ t : Trace, Had κ b h t 3 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed ∧ Binds Γ r b t d ∧
      sc.cts = hashes Γ t.score ∧ (sc.live = sc.cts.map fun ct => decide (Admits Γ.S (challenge Γ.S ct))) ∧ unpackF Γ.per t.scored = some sc.scores
  | .proved c => Earned Γ κ r b h c
  | .weighed w k => Earned Γ κ r b h w.called ∧ w.Ran C Γ r b k h
  | _ => True
/-- What the gates read of a run. -/
def Same (r r' : Pool.Run) : Prop := r'.ask = r.ask ∧ r'.place = r.place ∧ r'.ch = r.ch ∧ r'.toss = r.toss ∧ r'.ready = r.ready ∧ r'.spare = r.spare ∧ r'.list = r.list

variable {C O Γ κ r b} {h : List Event}
theorem Had.more {t n} (a : Had κ b h t n) (e : Event) : Had κ b (h ++ [e]) t n :=
  let ⟨m, u, u', z, z', z'', s, q⟩ := a; ⟨m, u, u', z, z', z'', s.trans (List.sublist_append_left ..), q⟩
theorem Earned.more {c} (a : Earned Γ κ r b h c) (e : Event) : Earned Γ κ r b (h ++ [e]) c :=
  let ⟨t, ⟨m, u, u', u'', z, z', z'', l, x, s, q⟩, g⟩ := a; ⟨t, ⟨m, u, u', u'', z, z', z'', l, x, s.trans (List.sublist_append_left ..), q⟩, g⟩
theorem passed_more {c y l σ} (a : Passed h c y l σ) (e : Event) : Passed (h ++ [e]) c y l σ :=
  let ⟨x, s, u, v⟩ := a; ⟨x, s, List.mem_append_left _ u, v⟩
theorem ran_more {w : Weighed} {k} (a : w.Ran C Γ r b k h) (e : Event) : w.Ran C Γ r b k (h ++ [e]) := by
  obtain ⟨m, x, l, σ, a1, a2⟩ := a
  exact ⟨m, x, l, σ, passed_more a1 e, a2⟩
theorem Holds.more {x : Phase} (a : Holds C Γ κ r b h x) (e : Event) : Holds C Γ κ r b (h ++ [e]) x := by
  cases x <;> first | trivial | exact Earned.more a e | exact ⟨a.1.more e, ran_more a.2 e⟩ | exact let ⟨t, a, q⟩ := a; ⟨t, a.more e, q⟩
theorem Same.answered {r' w k t m l σ} (s : Same r r') (a : Answered C O Γ r b w k t m l σ h) : Answered C O Γ r' b w k t m l σ h := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; exact a
theorem Same.earned {r' c} (s : Same r r') (a : Earned Γ κ r b h c) : Earned Γ κ r' b h c := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; exact a
theorem Same.ran {r' k} {w : Weighed} (s : Same r r') (a : w.Ran C Γ r b k h) : w.Ran C Γ r' b k h := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; exact a
theorem Same.holds {r'} {x : Phase} (s : Same r r') (a : Holds C Γ κ r b h x) : Holds C Γ κ r' b h x := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; cases x <;> exact a
theorem Holds.near {r'} {x : Phase} (a : Holds C Γ κ r b h x) (e : r'.ask = r.ask ∧ r'.place = r.place ∧ r'.sid = r.sid ∧ r'.toss = r.toss)
    (n : x.Late → r'.ready[b]! = r.ready[b]! ∧ r'.spare = r.spare) : Holds C Γ κ r' b h x := by
  cases x <;> first
    | trivial
    | simpa only [Holds, Earned, Earns, Weighed.Ran, Pool.Run.size, e.1, e.2.1, e.2.2.1, e.2.2.2, (n trivial).1, (n trivial).2] using a
    | simpa only [Holds, Drew, Binds, e.1, e.2.2.1, e.2.2.2] using a

/-- The step from p to q keeps what the gates read, and each block of q has its history. -/
def Went (C : Check.Fns) (Γ : Setting) (κ : Key) (h : List Event) (p q : Pool) : Prop :=
  Same p.run q.run ∧ q.waiting = p.waiting ∧ ∀ b, Holds C Γ κ p.run b h q.state[b]!
variable {p q : Pool} (ph : ∀ b, Holds C Γ κ p.run b h p.state[b]!) {e : Event} {zz : Aside}
include ph
theorem stay : Went C Γ κ (h ++ [e]) p p := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun b => (ph b).more e⟩
theorem put {d x} (st : q.state = p.state.set d x) (hx : Holds C Γ κ p.run d (h ++ [e]) x) (b : ℕ) : Holds C Γ κ p.run b (h ++ [e]) q.state[b]! := by
  rw [st, List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split
  · rename_i a; subst a; split
    · exact hx
    · trivial
  · simpa only [List.getElem!_eq_getElem?_getD] using (ph b).more e

theorem commit_went (cells : ∀ z f i, ∀ x ∈ κ.nonce z f i, x.1.cells.length = Γ.cells) {m u y} (s : p.commit cshake Γ κ m u = some (y, q)) :
    Went C Γ κ (h ++ [(.commit m u, y.map .send, zz)]) p q := by
  rcases y with e | out
  · obtain rfl := keep_error s; exact stay ph
  simp only [Pool.commit, keep_ok, bind_ok, sure_ok] at s
  obtain ⟨_, -, toss, -, d, hd, _, -, s⟩ := s
  split at s
  swap
  · exact (throw_ok.1 s).elim
  simp only [bind_ok, draw_ok, pure_ok, Prod.mk.injEq] at s
  obtain ⟨turn, -, ⟨x, i⟩, hx, rfl, rfl⟩ := s
  obtain ⟨l, all⟩ := grows (fun x a => x = some a) (fun x f v e => Option.bind_eq_some_iff.1 e) (fun a b e => Option.some.inj e) _
    (GlazeJoined.Rules.Sampled Γ κ) (fun s k t e => by
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
      obtain ⟨a, -, y, hy, rfl⟩ := e
      exact ⟨_, ⟨_, _, _, y, hy, rfl, rfl⟩, rfl⟩) _ _ _ hx
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨⟨[], _, _, [], [], [], [], [], [], []⟩, ⟨m, u, [], zz, zz, zz, List.sublist_append_right .., by simpa using block_named hd⟩,
    rfl, fun j hj => ?_⟩⟩
  dsimp only at l all
  obtain ⟨z, f, i, y, hy, e1, e2⟩ := all x[j] (List.getElem_mem (by omega))
  refine ⟨z, f, i, y, hy, by rw [getElem!_pos _ _ (by simp; omega)]; simpa using e1, ?_⟩
  rw [List.drop_left' (by simp [padCommit, digest, Mldsa.read]), cut_flat _ _ _ _ _ _ (by simp; omega) hj, List.getElem_zipIdx, ← e2, Nat.zero_add]; · rfl
  rintro ⟨w, n⟩ hw
  obtain ⟨z, f, i, y, hy, -, e2⟩ := all w (by obtain ⟨a, b⟩ := List.mem_zipIdx' hw; exact b ▸ List.getElem_mem a)
  simp only [Glaze.pack_length, List.length_zipWith, e2, cells z f i y hy, cellPad, List.length_map, List.length_range, min_self]
  simp only [Setting.cells, Setting.cb]; omega
theorem reveal_went {m M y} (s : p.reveal cshake Γ m M = some (y, q)) : Went C Γ κ (h ++ [(.reveal m κ.group κ.set M, y.map .send, zz)]) p q := by
  rcases y with e | out
  · obtain rfl := keep_error s; exact stay ph
  simp only [Pool.reveal, keep_ok, bind_ok, sure_ok, Pool.toss, orElse_ok] at s
  obtain ⟨toss, ht, d, hd, _, -, s⟩ := s
  split at s
  swap
  · exact (throw_ok.1 s).elim
  rename_i x seed e
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (pure_ok.1 s)
  have := ph d
  rw [e] at this
  obtain ⟨t, ⟨m₀, u, u', z, _, z'', a1, a2⟩, rfl, a3⟩ := this
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨{ t with reveal := m, M := M }, ⟨m₀, u, u', z, zz, z'', a1.append (List.Sublist.refl _),
    List.forall_mem_append.2 ⟨a2, by simpa using block_named hd⟩⟩, rfl, a3, toss, ht, rfl⟩⟩
theorem score_went {m u y} (s : p.score cshake Γ κ m u = some (y, q)) : Went C Γ κ (h ++ [(.score m u, y.map .send, zz)]) p q := by
  rcases after_cases s with ⟨e, rfl, rfl⟩ | ⟨⟨d, x, seed, bd⟩, ht, s⟩
  · exact stay ph
  simp only [test_ok] at ht
  obtain ⟨_, -, d', hd, _, -, ht⟩ := ht
  split at ht
  swap
  · cases ht
  rename_i x' seed' bd' e
  obtain ⟨rfl, rfl, rfl, rfl⟩ : d' = d ∧ x' = x ∧ seed' = seed ∧ bd' = bd := by simpa [pure, Except.pure] using ht
  rcases y with e' | out
  · exact keep_error s ▸ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl trivial⟩
  simp only [keep_ok, bind_ok, pure_ok, Prod.mk.injEq] at s
  obtain ⟨⟨sc, i⟩, hx, rfl, rfl⟩ := s
  obtain ⟨v, hv, ev⟩ := Option.map_eq_some_iff.1 (show Option.map _ _ = _ from hx)
  rcases v with _ | v <;> cases ev
  have l := (grows (fun x a => ExceptT.run x = some (.ok a)) (fun x f v e => GlazeJoined.Rules.bind_ok.1 e) (fun a b e => GlazeJoined.Rules.pure_ok.1 e) _
    (fun _ => True) (fun s k t e => by
      split_ifs at e
      · obtain ⟨a, -, rfl⟩ := GlazeJoined.Rules.map_ok.1 e; exact ⟨_, trivial, rfl⟩
      · obtain rfl := GlazeJoined.Rules.pure_ok.1 e; exact ⟨_, trivial, rfl⟩) _ _ _ hv).1
  have := ph d'
  rw [e] at this
  obtain ⟨t, ⟨m₀, v, u', z, z', _, a1, a2⟩, rfl, a3, a4⟩ := this
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨{ t with score := m, scored := packF sc }, ⟨m₀, v, u, z, z', zz, a1.append (List.Sublist.refl _),
    List.forall_mem_append.2 ⟨a2, by simpa using block_named hd⟩⟩, rfl, by rw [List.map_map]; exact a3, a4, rfl, rfl, l ▸ unpackF_packF sc⟩⟩

end Refine.GlazeLevers.Sign.Rules
