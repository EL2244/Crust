import Refine.GlazeLasting.Proof.History.Once
import Refine.GlazeJoined.Proof.Rules.Gates
/-! # What the history holds for a block in each phase -/
noncomputable section
namespace Refine.GlazeLasting.Sign.Rules
open Aeneas Aeneas.Std Rust glaze_lasting Classical
open glaze_lasting.error (Abort)
open Common (Bytes)
open Fips204 (R)
open Glaze (F cshake digest pack)
open Glaze.Steering (challenge Admits)
open GlazeJoined (Setting Key Drawn Bound setting keyOf context cut zeros packF unpackF padCommit cellPad)
open GlazeJoined.Rules (grows cut_flat unpackF_packF hashes)

variable (C : Check.Fns) (Γ : Setting) (κ : Key) (r : Pool.Run) (b : ℕ)
def padded (ctx seed : Bytes) (k : ℕ) (cells : List ℕ) : Bytes := pack 11 (List.zipWith (fun c r => (c + r) % 2 ^ 11) cells (cellPad cshake ctx seed k Γ.cells))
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
def Earned (tossed : Bool) (h : List Event) (c : Called) : Prop := ∃ t : Trace, t.In κ b tossed h ∧ t.Gated Γ κ r b c
/-- The request for Call toss that gave the view. -/
def Viewed (h : List Event) (c : Called) (s : Seen) : Prop := ∃ m, let n := r.size; let sent := (m.drop 12).take (22 * n)
  (∃ x, (.call m, x) ∈ h ∧ ∃ y, x.1 = .ok y) ∧ named m = b ∧ (cut 22 n sent).mapM (fun x => (unpackF 4 x).map Glaze.four) = some s.view.links ∧ s.view.links[r.place]! = c.link ∧
  s.strings = (m.drop (12 + 22 * n)).take (48 * n) ∧ s.view.digest = Strings.secondView cshake c.first sent s.strings (m.drop (12 + 70 * n)) ∧
  s.sums = MoulinUnaided.Wire.readMod Moulin.P (m.drop (12 + 70 * n))
def Holds {P : Type} (h : List Event) : Phase P → Prop
  | .committed x seed => ∃ t : Trace, Had κ b h t 1 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed
  | .bound x seed d => ∃ t : Trace, Had κ b h t 2 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed ∧ Binds Γ r b t d
  | .scored x seed d sc => ∃ t : Trace, Had κ b h t 3 ∧ t.seed = seed ∧ Drew Γ κ r b (x.map (·.y)) seed t.committed ∧ Binds Γ r b t d ∧
      sc.cts = hashes Γ t.score ∧ (sc.live = sc.cts.map fun ct => decide (Admits Γ.S (challenge Γ.S ct))) ∧ unpackF Γ.per t.scored = some sc.scores
  | .proved c => Earned Γ κ r b false h c
  | .fixed x => Earned Γ κ r b true h x.called
  | .tossed x s => Earned Γ κ r b true h x.called ∧ Viewed r b h x.called s
  | .weighed w k => Earned Γ κ r b w.tossed.isSome h w.called ∧ w.Ran C Γ r b k h
  | _ => True
/-- What the gates read of a run. -/
def Same (r r' : Pool.Run) : Prop := r'.ask = r.ask ∧ r'.place = r.place ∧ r'.ch = r.ch ∧ r'.toss = r.toss ∧ r'.record = r.record ∧ r'.list = r.list

variable {C Γ κ r b} {P : Type} {h : List Event}
theorem Had.more {t n} (a : Had κ b h t n) (e : Event) : Had κ b (h ++ [e]) t n :=
  let ⟨m, u, u', z, z', z'', s, q⟩ := a; ⟨m, u, u', z, z', z'', s.trans (List.sublist_append_left ..), q⟩
theorem Earned.more {o c} (a : Earned Γ κ r b o h c) (e : Event) : Earned Γ κ r b o (h ++ [e]) c :=
  let ⟨t, ⟨f, m, u, u', u'', z, z', z'', l, x, s, q⟩, g⟩ := a; ⟨t, ⟨f, m, u, u', u'', z, z', z'', l, x, s.trans (List.sublist_append_left ..), q⟩, g⟩
theorem passed_more {c y l σ} (a : Passed h c y l σ) (e : Event) : Passed (h ++ [e]) c y l σ :=
  let ⟨x, s, u, v⟩ := a; ⟨x, s, List.mem_append_left _ u, v⟩
theorem ran_more {w : Weighed} {k} (a : w.Ran C Γ r b k h) (e : Event) : w.Ran C Γ r b k (h ++ [e]) := by
  obtain ⟨m, s, t, v, x, l, σ, a1, a2, a3, a4, a5, a6⟩ := a
  refine ⟨m, s, t, v, x, l, σ, a1, a2, a3, a4, ?_, a6⟩
  generalize w.tossed = o at a5 ⊢
  cases o
  · exact ⟨passed_more a5.1 e, a5.2⟩
  · obtain ⟨⟨y, u, u'⟩, ⟨m', q, q'⟩, a5⟩ := a5
    exact ⟨⟨y, List.mem_append_left _ u, u'⟩, ⟨m', passed_more q e, q'⟩, a5⟩
theorem Holds.more {x : Phase P} (a : Holds C Γ κ r b h x) (e : Event) : Holds C Γ κ r b (h ++ [e]) x := by
  cases x <;> first | trivial | exact Earned.more a e | exact ⟨a.1.more e, ran_more a.2 e⟩ | exact ⟨a.1.more e, let ⟨m, ⟨x, u, u'⟩, v⟩ := a.2; ⟨m, ⟨x, List.mem_append_left _ u, u'⟩, v⟩⟩ |
    exact let ⟨t, a, q⟩ := a; ⟨t, a.more e, q⟩
theorem Same.answered {r' k t y} (s : Same r r') (a : Answered C r b k t y h) : Answered C r' b k t y h := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; exact a
theorem Same.earned {r' o c} (s : Same r r') (a : Earned Γ κ r b o h c) : Earned Γ κ r' b o h c := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; exact a
theorem Same.ran {r' k} {w : Weighed} (s : Same r r') (a : w.Ran C Γ r b k h) : w.Ran C Γ r' b k h := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; exact a
theorem Same.holds {r'} {x : Phase P} (s : Same r r') (a : Holds C Γ κ r b h x) : Holds C Γ κ r' b h x := by
  cases r; cases r'; obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := s; cases x <;> exact a
theorem Holds.early {r'} {x : Phase P} (a : Holds C Γ κ r b h x) (n : ¬ x.Late) (e : r'.ask = r.ask ∧ r'.sid = r.sid ∧ r'.toss = r.toss) :
    Holds C Γ κ r' b h x := by
  cases x <;> first | trivial | exact absurd trivial n | simpa only [Holds, Drew, Binds, e.1, e.2.1, e.2.2] using a

/-- The step from p to q keeps what the gates read, and each block of q has its history. -/
def Went (C : Check.Fns) (Γ : Setting) (κ : Key) (h : List Event) (p q : Pool P) : Prop :=
  Same p.run q.run ∧ q.waiting = p.waiting ∧ ∀ b, Holds C Γ κ p.run b h q.state[b]!
variable {p q : Pool P} (ph : ∀ b, Holds C Γ κ p.run b h p.state[b]!) {e : Event} {zz : Aside}
include ph
theorem stay : Went C Γ κ (h ++ [e]) p p := ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, fun b => (ph b).more e⟩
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
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨⟨[], _, _, [], [], [], [], [], [], []⟩, ⟨m, u, [], zz, zz, zz, List.sublist_append_right .., by simpa using block_named hd⟩,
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
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨{ t with reveal := m, M := M }, ⟨m₀, u, u', z, zz, z'', a1.append (List.Sublist.refl _),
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
  · exact keep_error s ▸ ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl trivial⟩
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
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, put ph rfl ⟨{ t with score := m, scored := packF sc }, ⟨m₀, v, u, z, z', zz, a1.append (List.Sublist.refl _),
    List.forall_mem_append.2 ⟨a2, by simpa using block_named hd⟩⟩, rfl, by rw [List.map_map]; exact a3, a4, rfl, rfl, l ▸ unpackF_packF sc⟩⟩

end Refine.GlazeLasting.Sign.Rules
