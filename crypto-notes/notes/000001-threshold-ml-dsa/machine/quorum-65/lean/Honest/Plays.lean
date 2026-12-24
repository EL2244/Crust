import Moulin.Loses
import Moulin.UCoins
import Honest.BSigns
import Honest.EndKey
import Honest.EndBat
import Lang.WfSound
/-! Honest sessions as plays of the game, and a program that loses. No theorem on security uses them. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Lang Classical Skel Control
noncomputable section

/-- Under the oracle function O, and for some value of each coin, T returns v. -/
def May {Q A α : Type} (O : Q → A) : Prog Q A α → α → Prop
  | .ret x, v => v = x
  | .ask q k, v => May O (k (O q)) v
  | .coin d k, v => ∃ b, d.Supp b ∧ May O (k b) v
/-- A move, and bytes with which the reply that the adversary sees ends. -/
abbrev Move := Moulin.Cmd XQ × Bytes
def Shows (a : Threshold.Ans) (out : Bytes) : Prop := ∃ l x, a = .seen l ∧ replies l = [(x, [])] ∧ out <:+ x
/-- The moves l lead from w to w', with these replies. -/
def Runs {σ : Type} (O : Oracle) (m : Machine XQ σ) (W : Num → Com) : World σ → List Move → World σ → Prop
  | w, [], w' => w' = w
  | w, c :: l, w' => ∃ r, May O (Moulin.step m W w c.1) r ∧ Shows r.1 c.2 ∧ Runs O m W r.2 l w'

/-- Calls at the places L of G, whose processes have the numbers from b on. -/
def calls (b : Nat) (G L : List Place) (e : Place → Entry) (inp : Place → Bytes) (msg : Bytes) (out : Place → Bytes) : List Move :=
  L.map fun i => (.call (b + G.idxOf i) (e i) (oct (inp i)) (oct msg), out i)
namespace Job
variable (O : Oracle) (J : Job) (W : Num → Com) (o : Ops) (U : Setup)
def who (i : Place) : Moulin.Id := (J.old, i.val)
def coins (i : Place) : Bytes := bytesOf (J.C.seed i) ++ le 8 (J.C.per i)
def makes (l : List Nat) : List Move := l.map fun j => (.make (J.old, j), (J.made O (Fin.ofNat 256 j)).1)
def starts (L : List Place) : List Move :=
  L.map fun i => (.start (J.who i) (J.entry i) (J.other i) J.a J.b (oct J.inp) (oct (J.coins i)), (J.start O W i).out)
/-- The starts and the first n rounds of a key generation or batch, with the messages of the coordinator of Job.run. -/
def moves (b : Nat) : Nat → List Move
  | 0 => J.starts O W (U.par J.C.hd).places
  | n + 1 => let s := J.run O W o U n; let R := U.par J.C.hd
    moves b n ++ calls b R.places (R.places.filter fun j => n = 0 ∨ Hears R (n + 1) j) (fun _ => if n = 0 then .first else .step)
      (coordinator o U J.C.hd J.C.name J.C.salt (n + 1) s.2 fun i => (s.1 i).out).2 [] fun i => ((J.run O W o U (n + 1)).1 i).out
/-- Make at all parties, and the key generation J. -/
def opening : List Move := J.makes O (List.range (W J.old).N) ++ J.moves O W o U 0 28
end Job
/-- The calls of a phase with the messages m, as in drive, where all who take the request are called by the entry e. -/
def phaseMoves (o : Ops) (R : Par) (rs : RS) (q : Req) (b : Nat) (e : Entry) (m : Said) : List Move :=
  let on := fun (c : Place → Prop) => calls b R.places (R.places.filter fun i => c i)
  on (· ∈ q.X1) (fun _ => e) (fun _ => q.ms ++ q.I.flatMap (le 2)) q.M m.m1 ++
  (on (fun i => i ∈ q.X2 ∧ ¬ q.Whole R) (fun _ => .phase) (unsealIn R q m.m1) [] m.m0 ++
  (on (· ∈ q.X2) (fun _ => .phase) (reply1 o R rs q m.m1 m.m0) [] m.m2 ++
  (on (· ∈ q.X3) (fun _ => .phase) (reply2 R q m.m2) [] m.m3 ++ on (· ∈ q.X3) (fun _ => .free) (freeIn o R q m.m3) [] m.m4)))

variable {O : Oracle} {W : Num → Com} {code : Entry → Lang.Proc}
theorem Gives.may {Q A α : Type} {O : Q → A} {T : Prog Q A α} {v : α} (h : Gives O T v) : May O T v := by
  induction T with
  | ret x => exact h
  | ask q k ih => exact ih _ h
  | coin d k ih => exact h.elim
theorem Runs.append {σ : Type} {m : Machine XQ σ} {l' w''} : ∀ {l w w'}, Runs O m W w l w' → Runs O m W w' l' w'' → Runs O m W w (l ++ l') w''
  | [], _, _, a, b => a ▸ b
  | _ :: _, _, _, ⟨r, x, y, a⟩, b => ⟨r, x, y, a.append b⟩

/-- No flag, and no answer as an approver. -/
structure Inv (w : World Store) : Prop where
  flag : w.flag = false
  said : ∀ P ∈ w.procs, P.said <+: P.calls
  begun : ∀ x ∈ w.begun, x.1.2 ∉ x.2.1
def tasks (w : World Store) : List (Moulin.Id × Moulin.Call) := w.procs.map fun P => (P.who, P.task)
def Mirror (w : World Store) (b : Nat) (G : List Place) (who : Place → Moulin.Id) (x : Place → PartyCode) : Prop :=
  ∀ i ∈ G, ∃ P, w.procs[b + G.idxOf i]? = some P ∧ P.who = who i ∧ P.store = (x i).store
def Files (w : World Store) (G : List Place) (who : Place → Moulin.Id) (x : Place → PartyCode) : Prop :=
  ∀ i ∈ G, (w.files.find? (·.1 = who i)).map (·.2) = (x i).file
structure Keeps (b : Nat) (w w' : World Store) : Prop where
  ek : w'.ek = w.ek
  secret : w'.secret = w.secret
  tasks : tasks w' = tasks w
  low : ∀ h, h < b → w'.procs[h]? = w.procs[h]?
theorem Keeps.trans {b w w' w''} (x : Keeps b w w') (y : Keeps b w' w'') : Keeps b w w'' :=
  ⟨y.ek.trans x.ek, y.secret.trans x.secret, y.tasks.trans x.tasks, fun h z => (y.low h z).trans (x.low h z)⟩

/-- World.run does what PartyCode.act does. -/
theorem run_act {w : World Store} {P : Proc Store} {c : Moulin.Call} {priv put e} {x : PartyCode} (hs : P.store = x.store)
    (hc : code c.e = JCode.entry e) (hb : c.e ≠ .begin) (cl : (x.act O e c.inp c.msg priv c.coins).clean) (I : Inv w) :
    let y := x.act O e c.inp c.msg priv c.coins
    ∃ r a, Gives O (w.run (codeMachine code) P c priv put) r ∧ Shows r.1 y.out ∧ r.2.flag = false ∧ (∀ x ∈ r.2.begun, x.1.2 ∉ x.2.1) ∧ r.2.ek = w.ek ∧
      r.2.secret = w.secret ∧ r.2.procs = put y.store a ∧
      (r.2.files = w.files ∧ y.file = x.file ∨ ∃ f, r.2.files = (P.who, f) :: w.files ∧ y.file = some f) := by
  have g : Gives O ((codeMachine code).exec c.e P.store ⟨c.inp, c.msg, priv, c.coins⟩)
      (trace O (JCode.entry e) [x.store.1, x.store.2, c.inp, c.msg, priv, c.coins]) := hs ▸ hc ▸ events_gives O (code c.e) _
  obtain ⟨-, c1, c2⟩ := cl
  intro y
  obtain ⟨t, g, c1, c2, y1, y2⟩ : ∃ t, Gives O ((codeMachine code).exec c.e P.store ⟨c.inp, c.msg, priv, c.coins⟩) t ∧ Ev.fault ∉ noLeak t ∧
      orderly (noLeak t) ∧ y.store = (stored t).getD x.store ∧ ∀ r, replies t = [r] → y.out <:+ r.1 ∧
        y.file = if r.2 = [] then x.file else some (r.1.take 6637, r.2) :=
    ⟨_, g, c1, c2, by simp only [y, PartyCode.act, marks, stored_noLeak], fun r k => by
      simp only [y, PartyCode.act, marks, replies_noLeak, k, List.headD_cons, and_true]
      split
      · exact List.suffix_refl _
      · exact List.drop_suffix ..⟩
  clear_value y
  obtain ⟨r, e1⟩ := List.length_eq_one_iff.1 (orderly_one (orderly_noLeak c2))
  refine ⟨_, _, g.map _, ⟨_, r.1, rfl, by rw [replies_see, e1]; rfl, (y2 r e1).1⟩, I.flag ▸ unflagged c1 c2, fun z m => ?_, rfl, rfl, by rw [hs, y1], ?_⟩
  · dsimp only at m
    split at m
    · next k => rcases List.mem_cons.1 m with rfl | m
                · exact (k.1.resolve_left hb).2
                · exact I.begun z m
    · exact I.begun z m
  · rw [(y2 r e1).2]
    by_cases k : r.2 = []
    · exact .inl (by simp [k, e1])
    · exact .inr ⟨_, by simp [k, e1], if_neg k⟩

theorem calls_run {b : Nat} {G : List Place} {who : Place → Moulin.Id} (inj : ∀ i ∈ G, ∀ j ∈ G, who i = who j → i = j)
    {e e' : Place → Entry} {inp out : Place → Bytes} {msg : Bytes} (hm : IsBytes msg) : ∀ (L : List Place) (w : World Store) (x : Place → PartyCode),
    L.Nodup → (∀ i ∈ L, i ∈ G ∧ e' i ∈ [Entry.first, .step, .phase, .free, .assist] ∧ code (e' i) = JCode.entry (e i) ∧ IsBytes (inp i) ∧
      ((x i).act O (e i) (inp i) msg [] []).clean ∧ out i = ((x i).act O (e i) (inp i) msg [] []).out) → Inv w → Mirror w b G who x →
    let y := fun i => if i ∈ L then (x i).act O (e i) (inp i) msg [] [] else x i
    ∃ w', Runs O (codeMachine code) W w (calls b G L e' inp msg out) w' ∧ Inv w' ∧ Keeps b w w' ∧ Mirror w' b G who y ∧
      (Files w G who x → Files w' G who y)
  | [], w, x, _, _, I, M => ⟨w, rfl, I, ⟨rfl, rfl, rfl, fun _ _ => rfl⟩, by simpa using M, by simp⟩
  | a :: L, w, x, n, h, I, M => by
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    obtain ⟨ga, he, hc, hi, cl, ho⟩ := h a List.mem_cons_self
    obtain ⟨P, hP, pw, ps⟩ := M a ga
    have lt := (List.getElem?_eq_some_iff.1 hP).1
    let c : Moulin.Call := ⟨e' a, 0, inp a, msg, []⟩
    obtain ⟨r, an, g, r0, r1, r2, r3, r4, r5, r6⟩ := run_act (O := O) (code := code) (w := w) (P := P) (c := c) (priv := []) (e := e a) (x := x a)
      (put := fun s z => w.procs.set (b + G.idxOf a) (if c.Counts z then
        { P with calls := P.calls ++ [c], said := if z then P.calls ++ [c] else P.said, store := s } else { P with store := s }))
      ps hc (fun z => by rw [show e' a = .begin from z] at he; simp at he) cl I
    obtain ⟨P', r5, p1, p2, p3, p4⟩ : ∃ P', r.2.procs = w.procs.set (b + G.idxOf a) P' ∧ P'.who = P.who ∧ P'.task = P.task ∧
        P'.store = ((x a).act O (e a) (inp a) msg [] []).store ∧ P'.said <+: P'.calls := by
      have s := I.said P (List.mem_of_getElem? hP)
      refine ⟨_, r5, ?_⟩
      split
      · refine ⟨rfl, rfl, rfl, ?_⟩
        dsimp only; split
        · exact List.prefix_refl _
        · exact s.trans (List.prefix_append ..)
      · exact ⟨rfl, rfl, rfl, s⟩
    let x' := fun i => if i = a then (x a).act O (e a) (inp a) msg [] [] else x i
    have same : ∀ i ∈ L, x' i = x i := fun i m => if_neg fun (z : i = a) => na (z ▸ m)
    have ne : ∀ i ∈ G, i ≠ a → b + G.idxOf a ≠ b + G.idxOf i := fun i m z k => z (by
      have := congrArg (G[·]?) (Nat.add_left_cancel k)
      simp only [Basics.at_idxOf ga, Basics.at_idxOf m] at this
      exact (Option.some.inj this).symm)
    obtain ⟨w', a1, a2, a3, a4, a5⟩ := calls_run inj hm L r.2 x' n
      (fun i m => by rw [same i m]; exact h i (List.mem_cons_of_mem _ m))
      ⟨r1, fun Q m => by rw [r5] at m; exact (List.mem_or_eq_of_mem_set m).elim (I.said Q) (· ▸ p4), r2⟩
      (fun i m => by
        by_cases z : i = a
        · subst z; exact ⟨P', by rw [r5, List.getElem?_set_self lt], p1.trans pw, p3.trans (by simp [x'])⟩
        · obtain ⟨Q, q⟩ := M i m
          exact ⟨Q, by rw [r5, List.getElem?_set_ne (ne i m z)]; exact q.1, q.2.1, by simpa [x', z] using q.2.2⟩)
    have ey : (fun i => if i ∈ L then (x' i).act O (e i) (inp i) msg [] [] else x' i) =
        fun i => if i ∈ a :: L then (x i).act O (e i) (inp i) msg [] [] else x i := funext fun i => by
      by_cases z : i = a
      · subst z; simp [na, x']
      · simp [z, x']
    rw [ey] at a4 a5
    refine ⟨w', ⟨r, Gives.may ?_, (show Shows r.1 (out a) from ho ▸ r0), a1⟩, a2, Keeps.trans ⟨r3, r4, ?_, fun k z => by rw [r5, List.getElem?_set_ne (by omega)]⟩ a3, a4, fun F => a5 fun i m => ?_⟩
    · simp only [Moulin.step, hP, oct_nat hi, oct_nat hm]
      rw [if_pos (by revert he; generalize e' a = u; cases u <;> simp)]
      exact g
    · rw [tasks, r5, List.map_set, p1, p2, tasks]
      obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.1 hP
      exact List.ext_getElem (by simp) fun k _ _ => by rw [List.getElem_set]; split; next z => subst z; simp
                                                       rfl
    · by_cases z : i = a
      · subst z
        rcases r6 with ⟨u, v⟩ | ⟨f, u, v⟩
        · rw [u, F i m]; simpa [x'] using v.symm
        · rw [u, List.find?_cons_of_pos (by simpa using pw)]; simpa [x'] using v.symm
      · have k : x' i = x i := if_neg z
        rcases r6 with ⟨u, v⟩ | ⟨f, u, v⟩
        · rw [u, F i m, k]
        · rw [u, List.find?_cons_of_neg (by simpa [pw] using fun y => z (inj i m a ga y.symm)), F i m, k]

theorem supp_cons {α : Type} {d : Dist α} {n a l} (h : d.Supp a) (h' : (iid d n).Supp l) : (iid d (n + 1)).Supp (a :: l) := by
  obtain ⟨u, a1, a2⟩ := h; obtain ⟨v, b1, b2⟩ := h'
  refine ⟨u * (v * 1), List.mem_flatMap.2 ⟨_, a1, List.mem_map.2 ⟨(a :: l, v * 1), List.mem_flatMap.2 ⟨_, b1, by simp [Dist.pure]⟩, rfl⟩⟩, ?_⟩
  rw [Rat.mul_one]; exact Rat.mul_pos a2 b2
theorem supp_unif {α : Type} {u : List α} {y : α} (h : y ∈ u) : (Dist.unif u).Supp y :=
  ⟨_, List.mem_map.2 ⟨y, h, rfl⟩, Rat.inv_pos.2 (Rat.natCast_pos.2 (List.length_pos_of_mem h))⟩
theorem supp_y (y : Y) : (Dist.unif (MM.univ Y)).Supp y := supp_unif (MM.mem_univ y)
theorem bytes_yAt {b : Bytes} (h : Octs 64 b) : bytesOf (yAt b 0) = b :=
  List.ext_getElem (by rw [length_bytesOf, h.1]) fun n _ c => by
    simp only [bytesOf, yAt, List.getElem_map, List.getElem_finRange, Nat.zero_add, List.getD_eq_getElem?_getD]
    show (b[n]?.getD 0) % 256 = _
    rw [List.getElem?_eq_getElem c]; exact Nat.mod_eq_of_lt (h.2 _ (List.getElem_mem c))
variable {h : ∀ d, (W d).Fit} {o : Ops} {J : Job}
/-- Keys and secrets at the parties l are those of the crew. -/
def Made (O : Oracle) (J : Job) (w : World Store) (l : List Nat) : Prop :=
  ∀ j ∈ l, w.ek (J.old, j) = some (J.made O (Fin.ofNat 256 j)).1 ∧ w.secret (J.old, j) = (J.made O (Fin.ofNat 256 j)).2
attribute [local irreducible] trace marks JCode.entry Lang.Proc.events iid Dist.unif in
theorem makes_run {U : Setup} (S : J.C.Sound U) (hc : code .make = JCode.entry .make) : ∀ (l : List Nat) (w : World Store), l.Nodup →
    (∀ j ∈ l, Honest W (J.old, j) ∧ w.ek (J.old, j) = none) → w.flag = false →
    ∃ w', Runs O (codeMachine code) W w (J.makes O l) w' ∧ w'.flag = false ∧ w'.procs = w.procs ∧ w'.files = w.files ∧ w'.begun = w.begun ∧
      Made O J w' l ∧ ∀ j, j ∉ l → w'.ek (J.old, j) = w.ek (J.old, j) ∧ w'.secret (J.old, j) = w.secret (J.old, j)
  | [], w, _, _, f => ⟨w, rfl, f, rfl, rfl, rfl, nofun, fun _ _ => ⟨rfl, rfl⟩⟩
  | a :: l, w, n, k, f => by
    obtain ⟨na, n⟩ := List.nodup_cons.1 n
    obtain ⟨k1, k2, -⟩ := S.2.2.1 (Fin.ofNat 256 a)
    have s := supp_cons (supp_y (yAt (J.C.kem (Fin.ofNat 256 a)) 0)) (supp_cons (supp_y (yAt (J.C.hedge (Fin.ofNat 256 a)) 0))
      (n := 0) (l := []) (by unfold iid; exact ⟨1, List.mem_singleton_self _, by decide⟩))
    have cl := make_clean (O := O) (coins_ok s)
    have e : [yAt (J.C.kem (Fin.ofNat 256 a)) 0, yAt (J.C.hedge (Fin.ofNat 256 a)) 0].flatMap bytesOf =
        J.C.kem (Fin.ofNat 256 a) ++ J.C.hedge (Fin.ofNat 256 a) := by simp [bytes_yAt k1, bytes_yAt k2]
    rw [e] at cl
    let t := trace O (JCode.entry .make) [[], [], [], [], [], J.C.kem (Fin.ofNat 256 a) ++ J.C.hedge (Fin.ofNat 256 a)]
    have em : J.made O (Fin.ofNat 256 a) = (replies t).headD ([], []) := by rw [Job.made, marks, replies_noLeak]
    have sh : replies (t.map (see (codeMachine code))) = [((J.made O (Fin.ofNat 256 a)).1, [])] := by
      have o : orderly t := not_not.1 (of_decide_eq_false (Bool.or_eq_false_iff.1 cl).2)
      obtain ⟨r, e1⟩ := List.length_eq_one_iff.1 (orderly_one o)
      rw [replies_see, em, e1]; rfl
    let v : World Store := { w with
      ek := E2E.upd w.ek (J.old, a) (some (J.made O (Fin.ofNat 256 a)).1), secret := E2E.upd w.secret (J.old, a) (J.made O (Fin.ofNat 256 a)).2
      flag := w.flag || t.any (·.isFault) || ¬ orderly t }
    have ne : ∀ j, j ≠ a → v.ek (J.old, j) = w.ek (J.old, j) ∧ v.secret (J.old, j) = w.secret (J.old, j) := fun j z =>
      ⟨if_neg fun c => z (Prod.mk.inj c).2, if_neg fun c => z (Prod.mk.inj c).2⟩
    obtain ⟨w', a1, a2, a3, a4, a5, a6, a7⟩ := makes_run S hc l v n
      (fun j m => let z := k j (List.mem_cons_of_mem _ m); ⟨z.1, (ne j fun c => na (c ▸ m)).1.trans z.2⟩) (f ▸ cl)
    refine ⟨w', ⟨(.seen (t.map (see (codeMachine code))), v), ?_, ⟨_, _, rfl, sh, List.suffix_refl _⟩, a1⟩, a2, a3, a4, a5, fun j m => ?_, fun j m => ?_⟩
    · simp only [Moulin.step]
      rw [if_pos (k a List.mem_cons_self)]
      refine ⟨_, s, Gives.may ?_⟩
      have g : Gives O ((codeMachine code).exec .make ((codeMachine code).blank 0 0) ⟨[], [], [], J.C.kem (Fin.ofNat 256 a) ++ J.C.hedge (Fin.ofNat 256 a)⟩) t := by
        show Gives O ((code .make).events _) t
        rw [hc]; exact events_gives ..
      dsimp only
      rw [e]
      simp only [v, em]
      exact g.map _
    · rcases List.mem_cons.1 m with rfl | m
      · exact ⟨(a7 j na).1.trans (if_pos rfl), (a7 j na).2.trans (if_pos rfl)⟩
      · exact a6 j m
    · have z := not_or.1 (mt List.mem_cons.2 m)
      exact ⟨(a7 j z.2).1.trans (ne j z.1).1, (a7 j z.2).2.trans (ne j z.1).2⟩

theorem input_congr {w w' : World Store} (a : w'.ek = w.ek) (b : w'.files = w.files) (p e d i) : w'.input W p e d i = w.input W p e d i := by
  simp only [World.input, World.comDescr, a, b]
/-- The first call of the process at place i. -/
def Job.task (O : Oracle) (J : Job) (W : Num → Com) (i : Place) : Moulin.Call :=
  ⟨J.entry i, J.other i, J.inp, (J.made O i).1 ++ ((J.added O W i).getD ([], [])).1, J.coins i⟩
theorem starts_run (bi : IsBytes J.inp) : ∀ (L : List Place) (w : World Store), Inv w → (∀ i ∈ L, Honest W (J.who i) ∧ w.ek (J.who i) = some (J.made O i).1 ∧
      w.secret (J.who i) = (J.made O i).2 ∧ (∃ x, J.added O W i = some x ∧ w.input W (J.who i) (J.entry i) (J.other i) J.inp = some x) ∧
      code (J.entry i) = JCode.entry (J.entry i) ∧ J.entry i ≠ .begin ∧ (J.start O W i).clean ∧ (J.start O W i).file = none) →
    ∃ w', Runs O (codeMachine code) W w (J.starts O W L) w' ∧ Inv w' ∧ w'.ek = w.ek ∧ w'.secret = w.secret ∧ w'.files = w.files ∧
      w'.procs = w.procs ++ L.map fun i => ⟨J.who i, J.task O W i, [], [], (J.start O W i).store⟩
  | [], w, I, _ => ⟨w, rfl, I, rfl, rfl, rfl, by simp⟩
  | a :: L, w, I, k => by
    obtain ⟨k1, k2, k3, ⟨x, k4, k5⟩, k6, k7, k8, k9⟩ := k a List.mem_cons_self
    have bc : IsBytes (J.coins a) := ib_app (ib_bytesOf _) (ib_le _ _)
    have et : J.task O W a = ⟨J.entry a, J.other a, J.inp, (J.made O a).1 ++ x.1, J.coins a⟩ := by rw [Job.task, k4]; rfl
    have es : J.start O W a = PartyCode.act O { store := (.replicate J.a 0, .replicate J.b 0) } (J.entry a) (J.task O W a).inp (J.task O W a).msg
        ((J.made O a).2 ++ x.2) (J.task O W a).coins := by rw [Job.start, et, k4]; rfl
    obtain ⟨r, _, g, r0, r1, r2, r3, r4, r5, r6⟩ := run_act (O := O) (code := code) (w := w)
      (P := ⟨J.who a, J.task O W a, [], [], (codeMachine code).blank J.a J.b⟩) (c := J.task O W a) (priv := (J.made O a).2 ++ x.2) (e := J.entry a)
      (x := { store := (.replicate J.a 0, .replicate J.b 0) }) (put := fun s _ => w.procs ++ [⟨J.who a, J.task O W a, [], [], s⟩]) rfl k6 k7 (es ▸ k8) I
    rw [← es] at r0 r5 r6
    have r6 : r.2.files = w.files := r6.elim (·.1) fun ⟨_, _, z⟩ => by rw [k9] at z; cases z
    obtain ⟨w', a1, a2, a3, a4, a5, a6⟩ := starts_run bi L r.2
      ⟨r1, fun P m => by rw [r5] at m; exact (List.mem_append.1 m).elim (I.said P) fun m => List.mem_singleton.1 m ▸ List.prefix_refl _, r2⟩
      fun i m => by rw [r3, r4, input_congr r3 r6]; exact k i (List.mem_cons_of_mem _ m)
    refine ⟨w', ⟨r, Gives.may ?_, r0, a1⟩, a2, a3.trans r3, a4.trans r4, a5.trans r6, by rw [a6, r5]; simp⟩
    simp only [Moulin.step, oct_nat bi, oct_nat bc, k2, k5, if_pos k1, k3]
    rw [et] at g
    exact g

theorem places_facts (S : Set O W h o J) (hk : J.C.hd.kind ≠ .reshare) : let G := ((setup W h).par J.C.hd).places
    G.Nodup ∧ ∀ i ∈ G, i.val < 128 ∧ i.val < (W J.old).N ∧ J.own i = J.old := by
  have ok := S.2.1.1.1
  refine ⟨?_, fun i m => ?_⟩
  · by_cases p : ((setup W h).par J.C.hd).pk
    · exact (ok.P_ok p).2.2.1.imp fun z => Fin.ne_of_lt z
    · rw [Par.places, ok.N_nil hk p, List.append_nil]; exact ok.S_sorted.imp fun z => Fin.ne_of_lt z
  · have c := place_old ok hk m
    have e : J.own i = J.old := if_neg (by omega)
    have := (S.2.2.2.2 i m).1
    rw [e, Nat.mod_eq_of_lt c] at this
    exact ⟨c, this, e⟩
theorem who_inj (J : Job) {G : List Place} : ∀ i ∈ G, ∀ j ∈ G, J.who i = J.who j → i = j := fun _ _ _ _ e => Fin.ext (Prod.mk.inj e).2

attribute [local irreducible] session coordinator marks JCode.entry in
/-- **A session of the program text is a play of the game.** -/
theorem moves_run (S : Set O W h o J) (hk : J.C.hd.kind ≠ .reshare) (hb : (W J.old).bad = []) (hc : ∀ e, e ≠ .assist → code e = JCode.entry e)
    {w : World Store} (I : Inv w) (M : Made O J w (List.range (W J.old).N))
    (hi : ∀ i ∈ ((setup W h).par J.C.hd).places, w.input W (J.who i) (J.entry i) (J.other i) J.inp = J.added O W i) (n : Nat) :
    let U := setup W h; let G := (U.par J.C.hd).places; let x := (J.run O W o U n).1
    ∃ w', Runs O (codeMachine code) W w (J.moves O W o U w.procs.length n) w' ∧ Inv w' ∧ w'.ek = w.ek ∧ w'.secret = w.secret ∧
      tasks w' = tasks w ++ G.map (fun i => (J.who i, J.task O W i)) ∧ (∀ k, k < w.procs.length → w'.procs[k]? = w.procs[k]?) ∧
      Mirror w' w.procs.length G J.who x ∧ (w.files = [] → Files w' G J.who x) := by
  intro U G
  obtain ⟨nd, pf⟩ := places_facts S hk
  induction n with
  | zero =>
    have en : ∀ i, J.entry i = .keygen ∨ J.entry i = .batch := fun i => by
      unfold Job.entry; cases k : J.C.hd.kind <;> simp_all
    obtain ⟨w', a1, a2, a3, a4, a5, a6⟩ := starts_run (code := code) S.2.2.1 G w I fun i m => by
      have T := tie_start S m
      have z := M i.val (List.mem_range.2 (pf i m).2.1)
      rw [show Fin.ofNat 256 i.val = i from Fin.ext (Nat.mod_eq_of_lt i.isLt)] at z
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 (S.2.2.2.2 i m).2.1
      exact ⟨⟨(pf i m).2.1, by show _ ∉ (W J.old).bad; rw [hb]; nofun⟩, z.1, z.2, ⟨x, e, (hi i m).trans e⟩,
        hc _ (by rcases en i with k | k <;> rw [k] <;> nofun), by rcases en i with k | k <;> rw [k] <;> nofun, T.clean, T.file⟩
    refine ⟨w', a1, a2, a3, a4, by simp [tasks, a6], fun k z => by rw [a6, List.getElem?_append_left z], fun i m => ?_, fun f i m => ?_⟩
    · refine ⟨⟨J.who i, J.task O W i, [], [], (J.start O W i).store⟩, ?_, rfl, rfl⟩
      rw [a6, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left, List.getElem?_map, Basics.at_idxOf m]; rfl
    · rw [a5, f]; exact (tie_start S m).file.symm
  | succ n ih =>
    obtain ⟨v, a1, a2, a3, a4, a5, a6, a7, a8⟩ := ih
    have T := (tie_run' S n).2
    have T' := (tie_run S (n + 1)).2
    have B := coordinator_bytes o U J.C.hd J.C.name (n + 1) (J.run O W o U n).2 S.2.1.2.2.2
      (b := fun i => ((J.run O W o U n).1 i).out) fun i m => by
        show IsBytes ((J.run O W o U n).1 i).out
        rw [(T i m).1.out]; exact (T i m).2
    have c : ∀ j ∈ G, (if n = 0 then j ∈ G else Hears (U.par J.C.hd) (n + 1) j) ↔ j ∈ G.filter fun j => n = 0 ∨ Hears (U.par J.C.hd) (n + 1) j :=
      fun j m => by by_cases z : n = 0 <;> simp [z, m]
    obtain ⟨w', b1, b2, b3, b4, b5⟩ := calls_run (O := O) (W := W) (code := code) (b := w.procs.length) (who_inj J) (e := fun _ => if n = 0 then .first else .step)
      (e' := fun _ => if n = 0 then .first else .step)
      (out := fun i => ((J.run O W o U (n + 1)).1 i).out) ib_nil _ v (J.run O W o U n).1 (nd.filter fun j => n = 0 ∨ Hears (U.par J.C.hd) (n + 1) j)
      (fun i m => by
        have g := (List.mem_filter.1 m).1
        have cl := (T' i g).clean
        rw [Job.run] at cl
        dsimp only at cl
        rw [if_pos ((c i g).2 m)] at cl
        exact ⟨g, by split <;> simp, hc _ (by split <;> nofun), B i, cl, by rw [Job.run]; dsimp only; rw [if_pos ((c i g).2 m)]⟩) a2 a7
    refine ⟨w', a1.append b1, b2, b3.ek.trans a3, b3.secret.trans a4, b3.tasks.trans a5, fun k z => (b3.low k z).trans (a6 k z), fun i m => ?_,
      fun f i m => ?_⟩
    · obtain ⟨P, p1, p2, p3⟩ := b4 i m
      refine ⟨P, p1, p2, p3.trans ?_⟩
      rw [Job.run]; dsimp only
      by_cases z : i ∈ G.filter fun j => n = 0 ∨ Hears (U.par J.C.hd) (n + 1) j
      · rw [if_pos z, if_pos ((c i m).2 z)]
      · rw [if_neg z, if_neg (mt (c i m).1 z)]
    · rw [b5 (a8 f) i m, Job.run]; dsimp only
      by_cases z : i ∈ G.filter fun j => n = 0 ∨ Hears (U.par J.C.hd) (n + 1) j
      · rw [if_pos z, if_pos ((c i m).2 z)]
      · rw [if_neg z, if_neg (mt (c i m).1 z)]

theorem mapM_eq {α β : Type} {f : α → Option β} {g : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (g a)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | a :: l, h => by simp [List.mapM_cons, h a (by simp), mapM_eq (l := l) fun x m => h x (by simp [m])]
theorem one_of {α β : Type} {f : α → β} : ∀ {l : List α}, (l.map f).Nodup → ∀ a ∈ l, ∀ b ∈ l, f a = f b → a = b
  | x :: l, n, a, ha, b, hb, e => by
    obtain ⟨n1, n2⟩ := List.nodup_cons.1 n
    rcases List.mem_cons.1 ha with u | u <;> rcases List.mem_cons.1 hb with v | v
    · rw [u, v]
    · exact absurd (List.mem_map.2 ⟨b, v, u ▸ e.symm⟩) n1
    · exact absurd (List.mem_map.2 ⟨a, u, v ▸ e⟩) n1
    · exact one_of n2 a u b v e
theorem single {w : World Store} (n : ((tasks w).map fun t => (t.1, t.2.coins)).Nodup) :
    ∀ P ∈ w.procs, ∀ P' ∈ w.procs, P'.who = P.who → P.task.coins = P'.task.coins → P.calls = P'.calls := fun P p P' p' a b => by
  rw [tasks, List.map_map] at n
  rw [one_of n P p P' p' (Prod.ext a.symm b)]
attribute [local irreducible] session Job.run coordinator marks JCode.entry call hello Job.moves Job.made Job.start oct Fips.verify Key.pk
theorem opening_run (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) (hc : ∀ e, e ≠ .assist → code e = JCode.entry e) :
    let U := setup W h; let G := (U.par J.C.hd).places; let x := (J.run O W o U 28).1
    ∃ w, Runs O (codeMachine code) W (start _) (J.opening O W o U) w ∧ Inv w ∧ Made O J w (List.range (W J.old).N) ∧
      tasks w = G.map (fun i => (J.who i, J.task O W i)) ∧ Mirror w 0 G J.who x ∧ Files w G J.who x := by
  intro U G x
  obtain ⟨v, a1, a2, a3, a4, a5, a6, -⟩ := makes_run (O := O) (W := W) (code := code) S.2.1 (hc _ nofun) (List.range (W J.old).N) (start _) List.nodup_range
    (fun j m => ⟨⟨List.mem_range.1 m, by show _ ∉ (W J.old).bad; rw [hb]; nofun⟩, rfl⟩) rfl
  obtain ⟨w, b1, b2, b3, b4, b5, -, b7, b8⟩ := moves_run S (by rw [hk]; nofun) hb hc (w := v) ⟨a2, by rw [a3]; nofun, by rw [a5]; nofun⟩ a6 (fun i m => by
    obtain ⟨c, -, e⟩ := (places_facts S (by rw [hk]; nofun)).2 i m
    have en : J.entry i = .keygen := by rw [Job.entry, hk]
    rw [Job.added, en, e, decide_eq_false (show ¬ 128 ≤ i.val by omega)]
    simp only [World.input, World.comDescr, Job.who, given, mapM_eq fun j m => (a6 j m).1, Option.map_some, comDescrOf, Job.partySlot,
      List.flatMap_def]
    rw [show (Fin.ofNat 128 i.val).val = i.val from Nat.mod_eq_of_lt c]; rfl) 28
  have z : v.procs.length = 0 := by rw [a3]; rfl
  rw [z] at b1 b7
  exact ⟨w, a1.append b1, b2, fun j m => by rw [b3, b4]; exact a6 j m, by rw [b5, tasks, a3]; rfl, b7, b8 a4⟩
theorem born_of {w w' : World Store} {G x y k fl} (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hG : G = ((setup W h).par J.C.hd).places)
    (t : tasks w = G.map (fun i => (J.who i, J.task O W i))) (M : Mirror w 0 G J.who x) (R : Reported W J ((setup W h).par J.C.hd).S x fl y k)
    (l : ∀ n, n < w.procs.length → w'.procs[n]? = w.procs[n]?) : w'.Born (codeMachine code) k.pk := by
  obtain ⟨i, hi⟩ := List.exists_mem_of_length_pos (l := ((setup W h).par J.C.hd).S) (by have := S.2.1.1.1.S_len; omega)
  obtain ⟨P, p1, -, p3⟩ := M i (hG ▸ List.mem_append_left _ hi)
  have m : (P.who, P.task) ∈ tasks w := List.mem_map.2 ⟨P, List.mem_of_getElem? p1, rfl⟩
  obtain ⟨j, -, e⟩ := List.mem_map.1 (t ▸ m)
  refine ⟨P, List.mem_of_getElem? ((l _ (List.getElem?_eq_some_iff.1 p1).1).trans p1), ?_, p3 ▸ (R i hi).2.2.1⟩
  rw [← (Prod.mk.inj e).2, Job.task, Job.entry, hk]

/-- **After a report the premises of the win hold on the program.** After a key generation that reports (honest_keygen), with nobody corrupt, the flag is
down and each signature that verifies under the key wins. -/
theorem keygen_opens (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) {fl y k}
    (R : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k) :
    ∃ w, Runs O (codeMachine JCode.entry) W (start _) (J.opening O W o (setup W h)) w ∧ w.flag = false ∧ ∀ M σ : Octets,
      Gives O (Fips.verify k.pk M.nat σ.nat) (some true) → Gives O (won (codeMachine JCode.entry) W w Fips.verify (oct k.pk, M, σ)) true := by
  obtain ⟨w, a1, a2, -, a4, a5, -⟩ := opening_run (code := JCode.entry) S hk hb fun _ _ => rfl
  have bk : (oct k.pk).nat = k.pk := oct_nat (JPf.key_bytes k)
  refine ⟨w, a1, a2.flag, fun M σ g => wins (v := some true) h a2.flag a2.said (single ?_) a2.begun
    (by dsimp only; rw [bk]; exact born_of S hk rfl a4 a5 R fun _ _ => rfl) (by dsimp only; rw [bk]; exact g) nofun⟩
  rw [a4, List.map_map]
  exact Basics.nodup_map (places_facts S (by rw [hk]; nofun)).1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1

/-- One round of a phase, at the places with c. -/
theorem lap_run {G : List Place} (nd : G.Nodup) {b} {c : Place → Prop} {e : Place → Entry} {e' : Entry} {inp : Place → Bytes} {msg : Bytes} {x : Place → PartyCode}
    {w : World Store} (he : e' ∈ [Entry.first, .step, .phase, .free, .assist]) (hc : ∀ i, c i → code e' = JCode.entry (e i)) (hi : ∀ i, IsBytes (inp i))
    (hm : IsBytes msg) (I : Inv w) (M : Mirror w b G J.who x) :
    let r := lap (fun (y : PartyCode) e inp msg => (y.act O e inp msg [] [], (y.act O e inp msg [] []).out)) c x e inp msg
    (∀ i, c i → (r i).1.clean) → ∃ w', Runs O (codeMachine code) W w (calls b G (G.filter fun i => c i) (fun _ => e') inp msg fun i => (r i).2) w' ∧
      Inv w' ∧ Keeps b w w' ∧ Mirror w' b G J.who fun i => (r i).1 := by
  intro r cl
  obtain ⟨w', a1, a2, a3, a4, -⟩ := calls_run (O := O) (W := W) (code := code) (b := b) (who_inj J) (e := e) (e' := fun _ => e') (inp := inp)
    (out := fun i => (r i).2) hm _ w x (nd.filter fun i => c i) (fun i m => by
      have z : c i := of_decide_eq_true (List.mem_filter.1 m).2
      have k := cl i z
      simp only [r, lap, if_pos z] at k ⊢
      exact ⟨(List.mem_filter.1 m).1, he, hc i z, hi i, k, trivial⟩) I M
  refine ⟨w', a1, a2, a3, fun i m => ?_⟩
  obtain ⟨P, p1, p2, p3⟩ := a4 i m
  refine ⟨P, p1, p2, p3.trans ?_⟩
  by_cases z : c i <;> simp [r, lap, z, m]

/-- The program whose entry for helpers has the text of the entry for approvers. It applies the test of an approver: it answers at a party in A
that has not approved, and refuses at a party outside A. -/
def lax (e : Entry) : Lang.Proc := if e = .assist then JCode.entry .begin else JCode.entry e

attribute [local irreducible] lap unsealIn reply1 reply2 freeIn calls in
theorem phase_run (hO : Tied O o) {R : Par} (nd : R.places.Nodup) {q : Req} (F : q.Form R) (hA : ∀ i ∈ q.X1, i ∈ inMask q.ms 16)
    {b} {w : World Store} (I : Inv w) (s : (Place → PartyCode) × RS) {P₀ : Place → SP}
    (T : ∀ i ∈ R.S, ∃ a fl, Tie W (setup W h) o J i (s.1 i) (P₀ i) a fl) (M : Mirror w b R.places J.who s.1) :
    ∃ w', Runs O (codeMachine lax) W w (phaseMoves o R s.2 q b .assist (phaseC O o R s.2 q s.1).1) w' ∧ Inv w' ∧ Keeps b w w' := by
  let U := setup W h
  have A : Alike (fun (y : PartyCode) e inp msg => (y.act O e inp msg [] [], (y.act O e inp msg [] []).out))
      (fun Q e inp msg => ((call o U Q e inp msg).2.1, outOf (call o U Q e inp msg).1)) fun i x P => ∃ a fl, Tie W U o J i x P a fl := by
    intro i x y e inp msg ⟨a, fl, t⟩ he hi hm
    have u := t.act hO he hi hm
    exact ⟨⟨_, _, u⟩, u.out, (call_all o _ t.seeded he inp msg).1⟩
  have cl : ∀ {x : Place → PartyCode} {P : Place → SP}, (∀ i ∈ R.S, ∃ a fl, Tie W U o J i (x i) (P i) a fl) → ∀ i ∈ R.S, (x i).clean :=
    fun t i m => let ⟨_, _, u⟩ := t i m; u.clean
  obtain ⟨-, f1, f2, s3, s2, s1, -⟩ := id F
  have un : ∀ b i, (unsealIn R q b i).getD 1 255 = 0 := fun b i => by unfold unsealIn; rfl
  unfold phaseC phaseMoves
  rw [drive_eq]
  dsimp only
  have i1 : ∀ _ : Place, IsBytes (q.ms ++ q.I.flatMap (le 2)) := fun _ => ib_app f1 (ib_flat fun _ _ => ib_le _ _)
  obtain ⟨t1, e1, b1⟩ := lap_alike A (c := (· ∈ q.X1)) (fun _ z => s1 z) T (e := fun i => if i ∈ inMask q.ms 16 then .begin else .assist)
    (fun i => by split <;> decide) i1 f2
  obtain ⟨w1, x1, y1, k1, m1⟩ := lap_run (O := O) (W := W) (code := lax) nd (c := (· ∈ q.X1)) (e := fun i => if i ∈ inMask q.ms 16 then .begin else .assist)
    (e' := .assist) (by simp) (fun i z => by rw [if_pos (hA i z)]; exact if_pos rfl) i1 f2 I M fun i z => cl t1 i (s1 z)
  have b1' := fun i => (congrFun e1 i).symm ▸ (b1 i).1 (by split <;> decide)
  clear e1 b1
  generalize lap _ _ s.1 _ _ _ = r1 at t1 x1 m1 b1' ⊢
  have B := fun u j m => phase_bytes o R s.2 F (b := fun j => (r1 j).2) (u := u) b1' j m
  have i0 := fun j => (B (fun _ => []) j fun _ => []).1
  obtain ⟨t0, e0, b0⟩ := lap_alike A (c := fun i => i ∈ q.X2 ∧ ¬ q.Whole R) (fun _ z => s1 (s2 z.1)) t1 (e := fun _ => .phase) (fun _ => by decide) i0 ib_nil
  obtain ⟨w0, x0, y0, k0, m0⟩ := lap_run (O := O) (W := W) (code := lax) nd (c := fun i => i ∈ q.X2 ∧ ¬ q.Whole R) (e := fun _ => .phase)
    (e' := .phase) (by simp) (fun _ _ => if_neg nofun) i0 ib_nil y1 m1 fun i z => cl t0 i (s1 (s2 z.1))
  have b0' := fun i => (congrFun e0 i).symm ▸ (b0 i).2 rfl (un _ i)
  clear e0 b0
  generalize lap _ _ (fun i => (r1 i).1) _ _ _ = r0 at t0 x0 m0 b0' ⊢
  have i2 := fun j => (B (fun j => (r0 j).2) j fun _ => []).2.1 (b0' j)
  obtain ⟨t2, -⟩ := lap_alike A (c := (· ∈ q.X2)) (fun _ z => s1 (s2 z)) t0 (e := fun _ => .phase) (fun _ => by decide) i2 ib_nil
  obtain ⟨w2, x2, y2, k2, m2⟩ := lap_run (O := O) (W := W) (code := lax) nd (c := (· ∈ q.X2)) (e := fun _ => .phase)
    (e' := .phase) (by simp) (fun _ _ => if_neg nofun) i2 ib_nil y0 m0 fun i z => cl t2 i (s1 (s2 z))
  generalize lap _ _ (fun i => (r0 i).1) _ _ _ = r2 at t2 x2 m2 ⊢
  have i3 := fun j => (B (fun _ => []) j fun j => (r2 j).2).2.2.1
  obtain ⟨t3, -⟩ := lap_alike A (c := (· ∈ q.X3)) (fun _ z => s1 (s2 (s3 z))) t2 (e := fun _ => .phase) (fun _ => by decide) i3 ib_nil
  obtain ⟨w3, x3, y3, k3, m3⟩ := lap_run (O := O) (W := W) (code := lax) nd (c := (· ∈ q.X3)) (e := fun _ => .phase)
    (e' := .phase) (by simp) (fun _ _ => if_neg nofun) i3 ib_nil y2 m2 fun i z => cl t3 i (s1 (s2 (s3 z)))
  generalize lap _ _ (fun i => (r2 i).1) _ _ _ = r3 at t3 x3 m3 ⊢
  have i4 := fun j => (B (fun _ => []) j fun j => (r3 j).2).2.2.2
  obtain ⟨t4, -⟩ := lap_alike A (c := (· ∈ q.X3)) (fun _ z => s1 (s2 (s3 z))) t3 (e := fun _ => .free) (fun _ => by decide) i4 ib_nil
  obtain ⟨w4, x4, y4, k4, -⟩ := lap_run (O := O) (W := W) (code := lax) nd (c := (· ∈ q.X3)) (e := fun _ => .free)
    (e' := .free) (by simp) (fun _ _ => if_neg nofun) i4 ib_nil y3 m3 fun i z => cl t4 i (s1 (s2 (s3 z)))
  exact ⟨w4, x1.append (x0.append (x2.append (x3.append x4))), y4, k1.trans (k0.trans (k2.trans (k3.trans k4)))⟩

theorem find_filter {α : Type} {p q : α → Bool} {a : α} : ∀ {l : List α}, l.find? p = some a → q a → (l.filter q).find? p = some a
  | x :: l, f, k => by
    by_cases c : p x
    · rw [List.find?_cons_of_pos c] at f; cases f; rw [List.filter_cons_of_pos k, List.find?_cons_of_pos c]
    · rw [List.find?_cons_of_neg c] at f
      by_cases d : q x
      · rw [List.filter_cons_of_pos d, List.find?_cons_of_neg c]; exact find_filter f k
      · rw [List.filter_cons_of_neg d]; exact find_filter f k

theorem lax_of (n : Nat) {J' : Job} (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) (S' : Set O W h o J') (hk' : J'.C.hd.kind = .batch)
    (same : J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = (session o (setup W h) J.C 28).file ∧
      ((setup W h).par J'.C.hd).places ⊆ ((setup W h).par J.C.hd).places ∧ ∀ i, J'.coins i ≠ J.coins i) {fl y k}
    (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k)
    {q : Req} (F : q.Form ((setup W h).par J'.C.hd)) (hA : ∀ i ∈ q.X1, i ∈ inMask q.ms 16) :
    let U := setup W h; let R := U.par J'.C.hd; let s := J'.run O W o U n; let b := (U.par J.C.hd).places.length
    ∃ w, Runs O (codeMachine lax) W (start _)
        (J.opening O W o U ++ (J'.moves O W o U b n ++ phaseMoves o R s.2 q b .assist (phaseC O o R s.2 q s.1).1)) w ∧ w.flag = false ∧
      ∀ σ : Octets, Gives O (Fips.verify k.pk q.M σ.nat) (some true) → Gives O (won (codeMachine lax) W w Fips.verify (oct k.pk, oct q.M, σ)) true := by
  intro U R s b
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := same
  have hc : ∀ e, e ≠ .assist → lax e = JCode.entry e := fun e z => if_neg z
  obtain ⟨w, a1, a2, a3, a4, a5, a6⟩ := opening_run (code := lax) S hk hb hc
  have lb : w.procs.length = b := by simpa [tasks] using congrArg List.length a4
  have em : ∀ i, J'.made O i = J.made O i := fun i => by rw [Job.made, Job.made, d2, d3]
  have ew : J'.who = J.who := funext fun i => by rw [Job.who, Job.who, d1]
  have p := places_facts S (by rw [hk]; nofun); have p' := places_facts S' (by rw [hk']; nofun)
  obtain ⟨v, b1, b2, -, -, b5, b6, b7, -⟩ := moves_run (code := lax) S' (by rw [hk']; nofun) (d1 ▸ hb) hc a2
    (fun j m => by rw [em, d1]; exact a3 j (d1 ▸ m)) (fun i m => by
      have en : J'.entry i = .batch := by rw [Job.entry, hk']
      obtain ⟨-, g2, g3, -⟩ := S'.2.2.2.2 i m
      have f := (a6 i (d5 m)).trans ((followsC O W h o J 28 S).2 i (d5 m)).2.2
      rw [Job.added, en] at g2 ⊢
      simp only [given, Option.isSome_map] at g2 ⊢
      obtain ⟨x, e⟩ := Option.isSome_iff_exists.1 g2
      have es : J'.partySlot i = J.partySlot i := by rw [Job.partySlot, Job.partySlot, (p'.2 i m).2.2, (p.2 i (d5 m)).2.2, d1]
      rw [← d4, e, Option.map_some] at f
      obtain ⟨z, f1, f2⟩ := Option.map_eq_some_iff.1 f
      simp only [World.input, ew, e, Option.map_some, es]
      rw [find_filter f1 (decide_eq_true (by
        rw [f2, ← (g3 x e).2, Job.bytesOfFile, filePub]
        simp only [List.append_assoc]
        exact List.take_left' (length_bytesOf _))), Option.map_some, f2]
      rfl) n
  rw [lb] at b1 b7
  obtain ⟨u, c1, c2, c3⟩ := phase_run S'.1 p'.1 F hA b2 s (fun i m => ⟨_, _, (tie_run S' n).2 i (List.mem_append_left _ m)⟩) b7
  have bk : (oct k.pk).nat = k.pk := oct_nat (JPf.key_bytes k)
  refine ⟨u, a1.append (b1.append c1), c2.flag, fun σ g => wins (v := some true) h c2.flag c2.said (single ?_) c2.begun
    (by dsimp only; rw [bk]; exact born_of S hk rfl a4 a5 rep fun n z => (c3.low n (lb ▸ z)).trans (b6 n z))
    (by dsimp only; rw [bk, oct_nat F.2.2.1]; exact g) nofun⟩
  rw [c3.tasks, b5, a4, List.map_append, List.map_map, List.map_map, ew]
  refine List.nodup_append.2 ⟨Basics.nodup_map p.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1,
    Basics.nodup_map p'.1 fun i m j m' e => who_inj J i m j m' (Prod.mk.inj e).1, fun a m a' m' e => ?_⟩
  obtain ⟨i, n, rfl⟩ := List.mem_map.1 m; obtain ⟨j, n', rfl⟩ := List.mem_map.1 m'
  obtain rfl := who_inj J i n j (d5 n') (Prod.mk.inj e).1
  exact d6 i (Prod.mk.inj e).2.symm
/-- **The play against lax.** J is a key generation that reports k, J' a batch on its stored shares, and q a request that names all who take it as
approvers. The coordinator of the honest runs calls each of them as a helper. Each reply of lax ends with the reply of the honest phase, the flag
stays down, and each signature on the message that verifies wins. lax_signs gives such a signature. -/
theorem lax_loses {J' : Job} (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) (S' : Set O W h o J') (hk' : J'.C.hd.kind = .batch)
    (same : J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = (session o (setup W h) J.C 28).file ∧
      ((setup W h).par J'.C.hd).places ⊆ ((setup W h).par J.C.hd).places ∧ ∀ i, J'.coins i ≠ J.coins i) {fl y k}
    (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k)
    {q : Req} (F : q.Form ((setup W h).par J'.C.hd)) (hA : ∀ i ∈ q.X1, i ∈ inMask q.ms 16) :
    let U := setup W h; let R := U.par J'.C.hd; let s := J'.run O W o U 20; let b := (U.par J.C.hd).places.length
    ∃ w, Runs O (codeMachine lax) W (start _)
        (J.opening O W o U ++ (J'.moves O W o U b 20 ++ phaseMoves o R s.2 q b .assist (phaseC O o R s.2 q (J'.after O W o U [])).1)) w ∧ w.flag = false ∧
      ∀ σ : Octets, Gives O (Fips.verify k.pk q.M σ.nat) (some true) → Gives O (won (codeMachine lax) W w Fips.verify (oct k.pk, oct q.M, σ)) true := by
  dsimp only
  rw [Job.after, List.foldl_nil]
  exact lax_of 20 S hk hb S' hk' same rep F hA
/-- The program itself gives an empty reply to these calls. -/
theorem helper_refuses (S : Set O W h o J) {i : Place} (m : i ∈ ((setup W h).par J.C.hd).places) {ms rest M : Bytes} (l : ms.length = 32)
    (b : IsBytes (ms ++ rest) ∧ IsBytes M) (hA : ((session o (setup W h) J.C 20).P i).i ∈ inMask ms 16) :
    (((J.run O W o (setup W h) 20).1 i).act O .assist (ms ++ rest) M [] []).out = [] := by
  rw [(((tie_run S 20).2 i m).act S.1 (by simp) b.1 b.2).out]
  generalize (session o (setup W h) J.C 20).P i = P at hA
  unfold call
  dsimp only
  repeat' split
  all_goals first | rfl | skip
  rw [Spec.begin, if_pos (fun z => by rw [List.take_left' l] at z; simpa [hA] using z.2.1)]
  rfl
theorem asm_check : (Program.check [JCode.j_asm]).isOk = true := by decide +kernel
theorem flat_len (f : Nat → Nat) : ∀ l : List Nat, (l.map fun i => le 2 (f i)).flatten.length = 2 * l.length
  | [] => rfl
  | a :: l => by rw [List.map_cons, List.flatten_cons, List.length_append, length_le, flat_len f l, List.length_cons]; omega
/-- Assemble replies bytes. -/
theorem asm_bytes {R k rs wh g c σ} {q : Req} {m : Said} (hM : IsBytes q.M ∧ q.M.length < 2 ^ 64)
    (e : marks O JCode.j_asm [[], [], asmIn o R k rs wh q m g c, q.M, [], []] = [.reply σ []]) : IsBytes σ := by
  have b : IsBytes (asmIn o R k rs wh q m g c) := ib_app (ib_app (ib_app (JPf.key_bytes k) (ib_le _ _)) fun x hx => by
    obtain ⟨_, a, z⟩ := List.mem_flatten.1 hx
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 a
    exact ib_le _ _ x z) (ib_encQ _)
  have l : (asmIn o R k rs wh q m g c).length < 2 ^ 64 := by
    unfold asmIn
    simp only [List.length_append, length_le, Moulin.length_encQ, tab, flat_len, List.length_map, List.length_range]
    rw [asm_pk, List.length_append, Pm.length_rho, Pm.length_pack (by decide)]
    decide
  have u : Ev.reply σ [] ∈ marks O JCode.j_asm [[], [], asmIn o R k rs wh q m g c, q.M, [], []] := e ▸ List.mem_singleton_self _
  unfold marks at u
  exact ((widths_sound (O := O) (O' := O) asm_check (List.mem_singleton_self _) (by
    simp only [List.forall_mem_cons]
    exact ⟨⟨by decide, nofun⟩, ⟨by decide, nofun⟩, ⟨l, b⟩, ⟨hM.2, hM.1⟩, ⟨by decide, nofun⟩, ⟨by decide, nofun⟩, nofun⟩) fun _ _ _ _ => rfl).2 (.reply σ [])
    (List.mem_filter.1 u).1).1
/-- The first reply of each holder that takes an honest request is not empty. -/
theorem first_reply (S : Set O W h o J) {k x d a wh} {q : Req} : let U := setup W h; let R := U.par J.C.hd; let rs := (J.run O W o U 20).2
    Ready o U J.C.hd k x d a rs wh (J.C.after o U []) → Asked U J.C.hd q (J.C.after o U []) →
    ∀ i ∈ q.X1, (phaseC O o R rs q (J.after O W o U [])).1.m1 i ≠ [] := by
  intro U R rs r a i m
  rw [(tie_phase (J := J) S.1 rs a.form (tie_after S [] nofun)).1]
  generalize J.C.after o U [] = P at r a ⊢
  have e : (phase o U R rs q P).1.m1 i = outOf (ans1 o U rs q (P i)) := by
    unfold phase drive
    dsimp only
    rw [if_pos m, ph_begin r a m]
  obtain ⟨j, z, n⟩ : ∃ j ∈ q.X1, j ≠ i := byContradiction fun n => by
    have := a.sets.1.1.length_le_of_subset (l₂ := [i]) fun j z => byContradiction fun c => n ⟨j, z, fun e => c (e ▸ List.mem_singleton_self _)⟩
    have := a.sets.1.2.2; have := r.ok.1.1.f_pos
    simp only [List.length_singleton] at *; omega
  rw [e, p1_out r (p1_S a m)]
  intro c
  have c := List.flatMap_eq_nil_iff.1 (List.append_eq_nil_iff.1 (List.append_eq_nil_iff.1 c).1).1 _
    (List.mem_map_of_mem (p1_oth.2 ⟨p1_S a z, n⟩))
  have l := congrArg List.length c
  unfold derive at l
  rw [length_take] at l
  cases l
open Sig.Assemble in
/-- **The program lax loses.** With the premises of lax_loses and those of honest_signs, on a message shorter than 2^64 bytes: the play of lax_loses
ends with the flag down, Assemble forms a signature from the bytes with which the replies of lax end, and this signature verifies and wins. At each
holder that takes the request these bytes are not empty at the first call, to which the program itself gives an empty reply. -/
theorem lax_signs {J' : Job} (S : Set O W h o J) (hk : J.C.hd.kind = .keygen) (hb : (W J.old).bad = []) (S' : Set O W h o J')
    (same : J'.old = J.old ∧ J'.C.kem = J.C.kem ∧ J'.C.hedge = J.C.hedge ∧ J'.C.file = (session o (setup W h) J.C 28).file ∧
      ((setup W h).par J'.C.hd).places ⊆ ((setup W h).par J.C.hd).places ∧ ∀ i, J'.coins i ≠ J.coins i) {fl y k}
    (rep : Reported W J ((setup W h).par J.C.hd).S (J.run O W o (setup W h) 28).1 fl y k)
    {q : Req} (hA : ∀ i ∈ q.X1, i ∈ inMask q.ms 16) (hM : q.M.length < 2 ^ 64) (x d a wh L g) :
    let U := setup W h; let R := U.par J'.C.hd; let s := J'.run O W o U 20; let rs := s.2; let P := J'.C.after o U []
    let b := (U.par J.C.hd).places.length
    Ready o U J'.C.hd k x d a rs wh P → Asked U J'.C.hd q P →
    let m := (phaseC O o R rs q (J'.after O W o U [])).1; let ψ := psiOf o R rs q m; let A := o.E.xa k.ρ
    evalH o.H (picksOf o.E A R rs.cs wh (evalH o.H (muProg k q.M)) ψ q.I) = some L →
    selected x d (withKits q.I (R.kits rs.cs q.I) L) = some g →
    let c := L.getD g 0; let e := (nonces q.I).getD (g / 2) 0; let wt := wtAt o R k rs wh q.I ψ g; let κ := offsetOf o k q.M wt c
    let zz := zOf (polyQ (response o R rs q m g) 0) (fun _ => 0) κ
    (∀ B, Gives O (Fips.expandA (rhoBytes k.ρ)) B → ∀ r ∈ B, 256 ≤ r.length) → ShortZ zz →
    Sig.Encode.weight (hOf A (high1 k) (toq c) zz (w1Of A wt κ)) ≤ 55 →
    (∀ i, i < 6 → ∀ j, j < 256 → (Sig.cmod (coef (toq c * low0 k i -
      (polyQ (fun n => a.q (2816 * e + n) + ypub R rs.cs rs.h e n) 0 (5 + i) + toq c * polysQ x (5 + i))) j) 8380417).natAbs ≤ 261120) →
    (∃ w, ∃ σ : Octets, Runs O (codeMachine lax) W (start _) (J.opening O W o U ++ (J'.moves O W o U b 20 ++ phaseMoves o R rs q b .assist m)) w ∧
      w.flag = false ∧ marks O JCode.j_asm [[], [], asmIn o R k rs wh q m g c, q.M, [], []] = [.reply σ.nat []] ∧
      Gives O (Fips.verify k.pk q.M σ.nat) (some true) ∧ Gives O (won (codeMachine lax) W w Fips.verify (oct k.pk, oct q.M, σ)) true) ∧
    q.X1 ≠ [] ∧ ∀ i ∈ q.X1, m.m1 i ≠ [] ∧ ((s.1 i).act O .assist (q.ms ++ q.I.flatMap (le 2)) q.M [] []).out = [] := by
  have H := honest_signs O W h o J' k x d a wh [] q L g S'
  dsimp only at H ⊢
  intro r t e1 e2 b0 b1 b2 b3
  obtain ⟨-, σ, s1, s2⟩ := H nofun r t e1 e2 b0 b1 b2 b3
  obtain ⟨w, a1, a2, a3⟩ := lax_loses S hk hb S' r.ok.2.1 same rep t.form hA
  have e := oct_nat (asm_bytes ⟨t.form.2.2.1, hM⟩ s1)
  refine ⟨⟨w, oct σ, a1, a2, by rw [e]; exact s1, by rw [e]; exact s2, a3 _ (by rw [e]; exact s2)⟩,
    fun z => by have := t.sets.1.2.2; rw [z] at this; exact Nat.not_lt_zero _ this, fun i m => ⟨first_reply S' r t i m, ?_⟩⟩
  refine helper_refuses S' (List.mem_append_left _ (p1_S t m)) (t.wide i m).1.1 ⟨ib_app t.form.2.1 (ib_flat fun _ _ => ib_le _ _), t.form.2.2.1⟩ ?_
  have z := (r.partySlot i (p1_S t m)).2.1
  rw [Crew.after, List.foldl_nil] at z
  rw [z]; exact hA i m
end
end Threshold.Moulin.Hon

/-- info: 'Threshold.Moulin.Hon.moves_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.moves_run
/-- info: 'Threshold.Moulin.Hon.keygen_opens' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.keygen_opens
/-- info: 'Threshold.Moulin.Hon.lax_loses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.lax_loses
/-- info: 'Threshold.Moulin.Hon.helper_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.helper_refuses
/-- info: 'Threshold.Moulin.Hon.lax_signs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Threshold.Moulin.Hon.lax_signs
