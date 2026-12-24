import Moulin.JBorneA
import Moulin.JLine
/-! At the end: the premise, the key and the message, from the game to the model. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Spec Classical

theorem num_inj : ∀ {a b : Bytes}, IsBytes a → IsBytes b → a.length = b.length → num a = num b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, e, _ | _ :: _, [], _, _, e, _ => by simp at e
  | x :: a, y :: b, ha, hb, e, h => by
    have hx := ha x List.mem_cons_self; have hy := hb y List.mem_cons_self
    have h' : x + 256 * num a = y + 256 * num b := h
    rw [show x = y by omega, num_inj (fun z m => ha z (List.mem_cons_of_mem _ m)) (fun z m => hb z (List.mem_cons_of_mem _ m))
      (by simpa using e) (by omega)]
theorem y_of_take {x x' : Big} (h : x.take 64 = x'.take 64) : x.y = x'.y := funext fun i => Fin.ext (by
  have := congrArg (·[i.val]?) h
  have l : i.val < 33554432 := by omega
  simpa [Big.take, tab, Big.byte, Big.y, l] using this)
theorem take_of_yAt {a b : Bytes} (ha : IsBytes a) (hb : IsBytes b) {n : Nat} (la : 64 * n ≤ a.length) (lb : 64 * n ≤ b.length)
    (h : ∀ k, k < n → yAt a (64 * k) = yAt b (64 * k)) : a.take (64 * n) = b.take (64 * n) := by
  apply List.ext_getElem
  · simp only [List.length_take]; omega
  · intro i h1 h2
    rw [List.length_take] at h1 h2
    have e := congrArg (fun y : Y => (y ⟨i % 64, Nat.mod_lt _ (by decide)⟩).val) (h (i / 64) (by omega))
    simp only [yAt_val ha, yAt_val hb, Nat.div_add_mod, List.getD_eq_getElem?_getD] at e
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at e
    simpa using e
theorem no_coll {τ : Table RCall Big} (hc : ¬ Coll τ) {c c' x x'} (h : look τ c = some x) (h' : look τ c' = some x') (e : x.y = x'.y) :
    c = c' := Classical.byContradiction fun n => hc ⟨c, c', x, x', h, h', n, e⟩

variable {W : Num → Com} {hW : ∀ d, (W d).Fit} {E : Env} {Ω : Pt → Big} {Rep : Option SP → Lang.Store → Prop} {w : World Lang.Store}
  {s : Shadow} {t : RWorld K} {b : BK} {gs : List (Option SP)} {fs : List (Id × File)} {u : Lim}
/-- Q is a process of the game that started as P and logged v. -/
structure Owns (W : Num → Com) (hW : ∀ d, (W d).Fit) (E : Env) (Ω : Pt → Big) (Rep : Option SP → Lang.Store → Prop) (w : World Lang.Store)
    (s : Shadow) (t : RWorld K) (b : BK) (Q : Proc Lang.Store) (P : SP) (v : REv) : Prop where
  mem : Q ∈ w.procs
  facts : Facts W Q P
  link : ∃ x, Linked (setup W hW) E W Ω Rep w s.keys t b Q P x
  logs : v ∈ logged (setup W hW) (opsOf Ω E) P Q.calls
theorem owner (h : Rel (setup W hW) E W Ω Rep w s t b gs fs u) {v : REv} (hv : v ∈ t.log) (h1 : ∀ p a, v ≠ .approved p a)
    (h2 : ∀ hd p k, v ≠ .wrote hd p k) : ∃ Q P, Owns W hW E Ω Rep w s t b Q P v := by
  obtain ⟨n, Q, P, a, c, e⟩ := h.log v hv h1 h2
  obtain ⟨hh, k⟩ := h.procs n Q a
  rw [c] at k
  obtain ⟨x, -, k⟩ := k
  exact ⟨Q, P, List.mem_of_getElem? a, facts hW hh k.started, ⟨x, k⟩, e⟩
/-- The run and the place that an entry names. -/
def names : REv → Option (Y × Place)
  | .tagged _ rid i _ _ | .failed _ rid i | .started rid i _ _ => some (rid, i)
  | _ => none
/-- Q took the reply c to round 1 in the run rid. -/
def Joined (U : Setup) (b : BK) (Q : Proc Lang.Store) (P : SP) (rid : Y) (c : Call) : Prop :=
  Q.calls.find? (·.e = .first) = some c ∧ IsBytes c.inp ∧ RidAt U b P rid c.inp
theorem Owns.joined {Q P v rid i} (h : Owns W hW E Ω Rep w s t b Q P v) (hn : names v = some (rid, i)) :
    P.i = i ∧ ∃ c, Joined (setup W hW) b Q P rid c := by
  obtain ⟨x, k⟩ := h.link
  have a := logged_names _ k.started.inv v h.logs
  cases v <;> cases hn
  · exact ⟨a.2.2.symm, k.rid _ a.2.1⟩
  · exact ⟨a.2.2.symm, k.rid _ a.2.1⟩
  · exact ⟨a.2.symm, k.rid _ a.1⟩
theorem find_prefix {l l' : List Call} {c : Call} (h : l <+: l') (a : l.find? (·.e = .first) = some c) : l'.find? (·.e = .first) = some c := by
  obtain ⟨z, rfl⟩ := h
  rw [List.find?_append, a]; rfl
theorem Owns.said {Q P v rid c} (h : Owns W hW E Ω Rep w s t b Q P v) (j : Joined (setup W hW) b Q P rid c) (hn : (names v).isSome) :
    Q.said.find? (·.e = .first) = some c := by
  obtain ⟨x, k⟩ := h.link
  have a := logged_names _ k.started.inv v (k.said.2 h.logs)
  cases z : Q.said.find? (·.e = .first) with
  | some d => exact (find_prefix k.said.1 z).symm.trans j.1
  | none =>
    have n := rid_first (o := opsOf Ω E) _ k.started.inv k.started.fresh.1 z
    cases v <;> cases hn <;> simp [n] at a
theorem joined_same {U : Setup} (hc : ¬ Coll b.1.ro) {Q Q' P P' rid c c'} (h : Joined U b Q P rid c) (h' : Joined U b Q' P' rid c') :
    P.hd = P'.hd ∧ P.name = P'.name ∧ (P.i = P'.i → P.nonce = P'.nonce) ∧
      c.inp.take (64 * (U.par P.hd).places.length) = c'.inp.take (64 * (U.par P.hd).places.length) := by
  obtain ⟨-, b1, l1, n1, x, a1, e1⟩ := h
  obtain ⟨-, b2, l2, n2, x', a2, e2⟩ := h'
  have e := no_coll hc a1 a2 (e1.trans e2.symm)
  injection e with e
  injection e with p1 p2 p3
  rw [← p1] at l2 n2 p3
  refine ⟨p1, p2, fun i => ?_, take_of_yAt b1 b2 l1 l2 fun k hk => ?_⟩
  · rw [← i, ← p3, n1] at n2; exact Option.some.inj n2
  · have := congrArg (·[k]?) p3
    simpa [noncesIn, tab, hk] using this
/-- Two starts with one task, place and nonce have equal coins and one public part. -/
theorem twins {U : Setup} (hc : ¬ Coll b.1.ro) {Q Q' : Proc Lang.Store} {P P'} (h : Started U W Ω b Q P) (h' : Started U W Ω b Q' P')
    (e1 : P.hd = P'.hd) (e2 : P.name = P'.name) (e3 : P.i = P'.i) (e4 : P.nonce = P'.nonce) :
    Q.task.coins = Q'.task.coins ∧ pubOf P = pubOf P' := by
  have ep : P.p = P'.p := by rw [← h.inv.me.2.1, ← h'.inv.me.2.1, e1, e3]
  constructor
  · obtain ⟨x, z, a1, a2, a3⟩ := h.nonce
    obtain ⟨x', z', c1, c2, c3⟩ := h'.nonce
    have e := no_coll hc a2 c2 (a3.symm.trans (e4.trans c3))
    injection e with p1 _
    have e := no_coll hc a1 c1 (y_of_take p1)
    injection e with _ e
    injection e with _ _ p2 p3
    obtain ⟨l1, b1⟩ := h.bytes.2
    obtain ⟨l2, b2⟩ := h'.bytes.2
    rw [← List.take_append_drop 64 Q.task.coins, ← List.take_append_drop 64 Q'.task.coins, ← bytes_yAt b1 (by omega),
      ← bytes_yAt b2 (by omega), p3, num_inj (fun y m => b1 y (List.mem_of_mem_drop m)) (fun y m => b2 y (List.mem_of_mem_drop m))
        (by simp only [List.length_drop]; omega) p2]
  · obtain ⟨f1, f2, f3, -, f5, f6, f7⟩ := h.fresh
    obtain ⟨g1, g2, g3, -, g5, g6, g7⟩ := h'.fresh
    obtain ⟨r1, r2, r3⟩ := h.inv.fresh f1
    obtain ⟨s1, s2, s3⟩ := h'.inv.fresh g1
    obtain ⟨u1, u2⟩ := h.inv.idle fun ⟨_, a, _⟩ => by rw [r2] at a; cases a
    obtain ⟨v1, v2⟩ := h'.inv.idle fun ⟨_, a, _⟩ => by rw [s2] at a; cases a
    simp only [pubOf, ep, h.inv.keyed, h'.inv.keyed, e1, e2, e3, e4, f1, f2, f3, f5, f6, f7, g1, g2, g3, g5, g6, g7, r1, r2, r3, s1, s2, s3,
      u1, u2, v1, v2]

theorem borne (h : Rel (setup W hW) E W Ω Rep w s t b gs fs u) (hc : ¬ Coll b.1.ro) (hb : ¬ w.NoGood W) : Borne (setup W hW) t := by
  intro hd rid L ⟨hne, ho⟩ hL
  have own : ∀ {v i}, v ∈ t.log → names v = some (rid, i) → ∃ Q P c, Owns W hW E Ω Rep w s t b Q P v ∧ P.i = i ∧
      Joined (setup W hW) b Q P rid c := fun {v i} hv hn => by
    obtain ⟨Q, P, k⟩ := owner h hv (fun _ _ e => by rw [e] at hn; cases hn) (fun _ _ _ e => by rw [e] at hn; cases hn)
    obtain ⟨a, c, j⟩ := k.joined hn
    exact ⟨Q, P, c, k, a, j⟩
  have ev : ∀ i ∈ ((setup W hW).par hd).hon ((setup W hW).par hd).places, ∃ v Q P c, Owns W hW E Ω Rep w s t b Q P v ∧ P.i = i ∧
      Joined (setup W hW) b Q P rid c ∧ P.hd = hd ∧ (names v).isSome := fun i hi => by
    rcases ho with ⟨r, th, ho⟩ | ho <;>
    · obtain ⟨Q, P, c, k, a, j⟩ := own (ho i hi) rfl
      obtain ⟨x, l⟩ := k.link
      exact ⟨_, Q, P, c, k, a, j, (logged_names _ l.started.inv _ k.logs).1.symm, rfl⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨v₀, Q₀, P₀, c₀, k₀, -, j₀, rfl, -⟩ := ev i₀ hi₀
  obtain ⟨x₀, l₀⟩ := k₀.link
  have pl := k₀.facts.places_eq l₀.started.inv
  have len : (places W Q₀.run).length = ((setup W hW).par P₀.hd).places.length := by rw [pl, List.length_map]
  have inn : ∀ {v Q P c}, Owns W hW E Ω Rep w s t b Q P v → Joined (setup W hW) b Q P rid c → (names v).isSome →
      Q.In W (idOf Q₀.run P.i) Q₀.run (c₀.inp.take (64 * (places W Q₀.run).length)) := fun k j hn => by
    obtain ⟨a1, a2, -, a4⟩ := joined_same hc j₀ j
    have r := (k₀.facts.same k.facts a1).2.2 a2
    exact ⟨by rw [r]; exact k.facts.who, r.symm, _, k.said j hn, by rw [len]; exact a4.symm⟩
  refine Classical.byContradiction fun hn => hb ⟨Q₀.run, c₀.inp.take (64 * (places W Q₀.run).length), L.map (idOf Q₀.run), ?_,
    fun p hp hh => ?_, fun p hp hh => ?_⟩
  · unfold RO.Supports at hL
    unfold Supports
    dsimp only
    rw [k₀.facts.run.1]
    by_cases c : P₀.hd.kind = .batch
    · rw [if_pos c, k₀.facts.com_eq, (need_eq ..).2] at hL
      obtain ⟨g1, g2, g3⟩ := (k₀.facts.sign c).2.1
      have he := k₀.facts.holders_eq (hW := hW) c
      have hl := congrArg List.length he
      have lo := fun j m => l₀.started.inv.ok.S_old j (hL.2.1 m)
      rw [List.length_map, List.length_map] at hl
      rw [if_pos (decide_eq_true c), he, hl, List.length_map]
      rw [← k₀.facts.run.2.2.2.2] at g1 g2 g3
      refine ⟨g1, g2, hl ▸ g3, List.pairwise_map.2 (hL.1.imp_of_mem fun ha hb ne e => ne (Fin.ext ?_)), List.map_subset _ hL.2.1, hL.2.2⟩
      rw [idOf_low _ (lo _ ha), idOf_low _ (lo _ hb)] at e
      exact (Prod.mk.inj e).2
    · rw [if_neg c] at hL
      rw [if_neg (by simpa using c), pl, hL]
  · rw [pl] at hp
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    obtain ⟨v, Q, P, c, k, rfl, j, -, hn⟩ := ev j (List.mem_filter.2 ⟨hj, by rw [k₀.facts.honest hh]; rfl⟩)
    exact ⟨Q, k.mem, inn k j hn⟩
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
    refine Classical.byContradiction fun hs => hn ⟨j, List.mem_filter.2 ⟨hj, by rw [k₀.facts.honest hh]; rfl⟩, ?_⟩
    have two : ∀ {v v'}, v ∈ t.log → v' ∈ t.log → names v = some (rid, j) → names v' = some (rid, j) →
        ∃ l, Line (setup W hW) l ∧ v ∈ l ∧ v' ∈ l := fun hv hv' n n' => by
      obtain ⟨Q, P, c, k, a, e⟩ := own hv n
      obtain ⟨Q', P', c', k', a', e'⟩ := own hv' n'
      obtain ⟨x, l⟩ := k.link
      obtain ⟨x', l'⟩ := k'.link
      obtain ⟨a1, a2, a3, -⟩ := joined_same hc e e'
      have ei := a.trans a'.symm
      obtain ⟨t1, t2⟩ := twins hc l.started l'.started a1 a2 ei (a3 ei)
      by_cases c1 : Q.said <+: Q'.calls
      · exact ⟨_, line l.started.inv l'.started.inv t2 l.started.fresh.1 c1 (l.loud.pre l.said.1) l'.loud, List.mem_append_left _ (l.said.2 k.logs), List.mem_append_right _ k'.logs⟩
      by_cases c2 : Q'.said <+: Q.calls
      · exact ⟨_, line l'.started.inv l.started.inv t2.symm l'.started.fresh.1 c2 (l'.loud.pre l'.said.1) l.loud, List.mem_append_right _ k.logs,
          List.mem_append_left _ (l'.said.2 k'.logs)⟩
      exact absurd ⟨Q, k.mem, Q', k'.mem, a ▸ inn k e (by rw [n]; rfl), a' ▸ inn k' e' (by rw [n']; rfl), t1, c1, c2⟩ hs
    refine ⟨fun _ _ _ _ _ a a' => ?_, fun _ _ _ a a' => ?_, fun _ _ _ a a' => ?_⟩ <;> obtain ⟨l, m, m1, m2⟩ := two a a' rfl rfl
    · exact m.1 _ _ _ _ _ _ _ _ _ m1 m2
    · exact m.2.1 _ _ _ _ _ _ _ m1 m2
    · exact m.2.2 _ _ _ _ _ _ _ m1 m2

theorem signed (h : Rel (setup W hW) E W Ω Rep w s t b gs fs u) {k : Key} {M : Bytes} (hs : RSigned (setup W hW) t k M) :
    w.Signed W k.pk M := by
  obtain ⟨hd, rid, k', th, I, ms, L, hb, hk, e, hm, nd, sub, n1, n2, hne, ha⟩ := hs
  have ev : ∀ i ∈ ((setup W hW).par hd).hon L, ∃ Q P, Facts W Q P ∧ P.hd = hd ∧ P.i = i ∧ ((setup W hW).par hd).Ok ∧
      (Q.who, asked ms, (Q.task.msg.drop 1248).take 1952, M) ∈ w.begun := fun i hi => by
    obtain ⟨Q, P, o⟩ := owner h (ha i hi) nofun nofun
    obtain ⟨x, l⟩ := o.link
    have a := logged_names _ l.started.inv _ o.logs
    exact ⟨Q, P, o.facts, a.1.symm, a.2.2.symm, a.1 ▸ l.started.inv.ok, l.begun _ _ _ _ _ _ _ hm o.logs⟩
  obtain ⟨i₀, hi₀⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨Q₀, P₀, f₀, rfl, -, ok, -⟩ := ev i₀ hi₀
  have lo := fun j m => idOf_low Q₀.run (ok.S_old j (sub m))
  rw [f₀.com_eq] at n1 n2
  refine ⟨Q₀.run.2.1, asked ms, L.map (·.val), ⟨by rw [List.length_map]; exact Nat.le_trans (need_eq ..).1 n1, Nat.le_trans n2 ?_,
    List.pairwise_map.2 (nd.imp fun ne e => ne (Fin.ext e)), fun i hi => ?_⟩, fun i hi hh => ?_⟩
  · rw [List.filter_map, List.length_map, ← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
    exact List.countP_mono_left fun j _ a => decide_eq_true (mem_asked (of_decide_eq_true a))
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    have m := List.mem_map_of_mem (f := idOf Q₀.run) (sub hj)
    rw [← f₀.holders_eq (hW := hW) hb, lo j hj, f₀.run.2.2.2.2] at m
    obtain ⟨u, hu, z⟩ := List.mem_map.1 m
    exact (f₀.sign hb).2.1.2.1 _ ((Prod.mk.inj z).2 ▸ hu)
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hi
    rw [← lo j hj] at hh ⊢
    obtain ⟨Q, P, f, a1, a2, -, a3⟩ := ev j (List.mem_filter.2 ⟨hj, by rw [f₀.honest hh]; rfl⟩)
    have sm := f.same f₀ a1
    rw [f.who, (f.sign (a1 ▸ hb)).2.2 k' (a1 ▸ hk), e, a2, idOf, sm.1, sm.2.1] at a3
    exact a3

theorem born (h : Rel (setup W hW) E W Ω Rep w s t b gs fs u) {code : Entry → Lang.Proc} {o : Forgery}
    (hb : w.Born (codeMachine code) o.1.nat) : RBorn t (forgery o s).1 ∧ (forgery o s).1.pk = o.1.nat := by
  obtain ⟨Q, hq, he, hv⟩ := hb
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hq
  have hv : Q.store.1.take 1953 = 5 :: o.1.nat := hv
  have k := (h.procs n Q hn).2
  split at k
  · refine absurd ?_ k.2.2
    rw [← List.take_append_drop 1953 Q.store.1, hv]; rfl
  · obtain ⟨x, -, l⟩ := k
    obtain ⟨k, hk, e⟩ := l.born _ he hv
    unfold forgery
    cases f : s.keys.find? fun k => k.pk = o.1.nat with
    | none => exact absurd (decide_eq_true e) (List.find?_eq_none.1 f k hk)
    | some z =>
      have g := List.find?_some f
      exact ⟨h.keys z (List.mem_of_find?_eq_some f), of_decide_eq_true g⟩
end Threshold.Moulin
