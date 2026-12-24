import Refine.Nunatak.Statement.JoinedBound
import Refine.Nunatak.Witness.KeygenPublicPlay
import Refine.Nunatak.Witness.JoinedPlay
import Refine.Nunatak.Proof.Keygen.Bind.Top
import Nunatak.Engine.Keygen.Proof.Bind.Rare
/-! # An honest run between two instances, of one run or of two -/
noncomputable section
namespace Refine.Nunatak.Joined.Bound.Witness
open Classical Aeneas Aeneas.Std Common Rust _root_.Nunatak _root_.Nunatak.Protocol Function
open _root_.Nunatak.Engine.Keygen (Str32 PState third)
open _root_.Nunatak.Engine.Keygen.Bind (Note)
open _root_.Nunatak.Whole.Bound renaming pairAt → runOf
open Refine.Nunatak.Keygen Refine.Nunatak.Keygen.Witness
open Refine.Nunatak.Keygen.Game (Takes honest_cases)
open Refine.Nunatak.Keygen.Linked (Identity Keyed called)
open Refine.Nunatak.Wire (world)

variable {B : Keygen.Hashes} (c : Party) (ρ : Roles) (n : Str32) (cs : Party → (kem B).Coins)
/-- Two starts, and then key generation between the instances of pair k, in which the corrupt party follows the protocol. -/
def crossRun (k : ℕ) : Prog (Run B) Run.Reply Bytes := do
  call (R := Run.Reply) (.start ρ)
  call (R := Run.Reply) (.start ρ)
  bears (fun r i x last => call (R := Run.Reply) (.deliver (runOf c k i) i (if r = 2 then last else x) (some (runOf c k (third i c)))))
    (thinks cs fun z => call (R := Run.Reply) (.oracle z)) c ρ 10 0 (.init c ρ n) [[], [], []] []

variable {c ρ n cs} {C : Keygen.Linked.Outside B} {T : Keygen.Game.Tables B × Whole.Tables} {keys : Identity}
/-- Two tables hold the same of party i. -/
def Alike (t v : Linked.Table B) (i : Party) : Prop := t.fresh i = v.fresh i ∧ t.coins i = v.coins i ∧ t.phase i = v.phase i ∧
  (∀ s, t.sent s i = v.sent s i) ∧ t.bound i = v.bound i
theorem Alike.trans {t u v : Linked.Table B} {i} (a : Alike t u i) (b : Alike u v i) : Alike t v i :=
  ⟨a.1.trans b.1, a.2.1.trans b.2.1, a.2.2.1.trans b.2.2.1, fun s => (a.2.2.2.1 s).trans (b.2.2.2.1 s), a.2.2.2.2.trans b.2.2.2.2⟩
theorem Alike.symm {t v : Linked.Table B} {i} (a : Alike t v i) : Alike v t i :=
  ⟨a.1.symm, a.2.1.symm, a.2.2.1.symm, fun s => (a.2.2.2.1 s).symm, a.2.2.2.2.symm⟩
theorem called_alike {t v v' : Linked.Table B} {i x z y o} (a : Alike t v i) (e : called c C T.1 keys v i x z y = some (o, v')) :
    ∃ t', called c C T.1 keys t i x z y = some (o, t') ∧ Alike t' v' i ∧ ∀ j ≠ i, Alike t' t j ∧ Alike v' v j := by
  have still (u : Linked.Table B) (ph) (j) (d : j ≠ i) : Alike { u with phase := update u.phase i ph } u j :=
    ⟨rfl, rfl, update_of_ne d .., fun _ => rfl, rfl⟩
  have stop (ph) : Alike { t with phase := update t.phase i ph } { v with phase := update v.phase i ph } i :=
    ⟨a.1, a.2.1, by simp only [update_self], a.2.2.2.1, a.2.2.2.2⟩
  have moved (u : Linked.Table B) (ph s w d) (j) (hj : j ≠ i) : Alike { u with
      phase := update u.phase i ph, sent := update u.sent s (update (u.sent s) i w), bound := update u.bound i d } u j := by
    refine ⟨rfl, rfl, update_of_ne hj .., fun r => ?_, update_of_ne hj ..⟩
    by_cases x : r = s
    · subst x; simp only [update_self, update_of_ne hj]
    · simp only [update_of_ne x]
  have live (ph s w d) : Alike
      { t with phase := update t.phase i ph, sent := update t.sent s (update (t.sent s) i w), bound := update t.bound i d }
      { v with phase := update v.phase i ph, sent := update v.sent s (update (v.sent s) i w), bound := update v.bound i d } i := by
    refine ⟨a.1, a.2.1, by simp only [update_self], fun r => ?_, by simp only [update_self]⟩
    by_cases x : r = s
    · subst x; simp only [update_self]
    · simp only [update_of_ne x, a.2.2.2.1]
  unfold called at e ⊢
  dsimp only at e ⊢
  rw [a.1, a.2.1, a.2.2.2.2]
  obtain ⟨z', ez, e⟩ := Option.bind_eq_some_iff.1 e
  rw [ez, Option.bind_some]
  by_cases one : x.step.val = 1
  · rw [if_pos one] at e ⊢
    obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
    rw [er]
    rcases r with _ | _ <;> cases e
    exacts [⟨_, rfl, live .., fun j d => ⟨moved t _ _ _ _ j d, moved v _ _ _ _ j d⟩⟩, ⟨_, rfl, stop _, fun j d => ⟨still t _ j d, still v _ j d⟩⟩]
  rw [if_neg one] at e ⊢
  by_cases two : x.step.val = 2
  · rw [if_pos two] at e ⊢
    obtain ⟨d, ed, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨y', ey, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
    rw [ed, Option.bind_some, ey, Option.bind_some, er]
    rcases r with _ | _ <;> cases e
    exacts [⟨_, rfl, live .., fun j d => ⟨moved t _ _ _ _ j d, moved v _ _ _ _ j d⟩⟩, ⟨_, rfl, stop _, fun j d => ⟨still t _ j d, still v _ j d⟩⟩]
  rw [if_neg two] at e ⊢
  by_cases nine : x.step.val = 9
  · rw [if_pos nine] at e ⊢
    obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
    rw [er]
    rcases r with _ | _ <;> cases e <;> exact ⟨_, rfl, stop _, fun j d => ⟨still t _ j d, still v _ j d⟩⟩
  rw [if_neg nine] at e ⊢
  obtain ⟨r, er, e⟩ := Option.map_eq_some_iff.1 e
  rw [er]
  rcases r with _ | _ <;> cases e
  exacts [⟨_, rfl, live .., fun j d => ⟨moved t _ _ _ _ j d, moved v _ _ _ _ j d⟩⟩, ⟨_, rfl, stop _, fun j d => ⟨still t _ j d, still v _ j d⟩⟩]

variable (W : Words64) (P : Game.Points B T.1) (t : Takes B) (k : Correct B) (Y : Keyed keys)
section Parts
variable {fresh : Party → Str32} {coins : Party → Party → (kem B).Coins} {K : Party → ℕ}
variable (c ρ n cs C T keys fresh coins K) in
/-- The note of the run that holds the instance of party i, after s rounds. -/
structure NotedAt (i : Party) (s : ℕ) (m : Note (kem B)) : Prop where
  roles : m.roles = ρ
  own : 1 ≤ s → m.own i = some (hellos C T.1 c fresh coins n cs i)
  heard : 2 ≤ s → m.digest i = some (read64 (runDigest C T.1 c ρ keys fresh coins n cs))
  passed : 3 ≤ s → m.passed i = some (K (third i c))
theorem NotedAt.other {i j s m} (h : NotedAt c ρ n cs C T keys fresh coins K j s m) (d : j ≠ i) (N r z src o) :
    NotedAt c ρ n cs C T keys fresh coins K j s (Keygen.Bound.noted c N m i r z src o) := by
  unfold Keygen.Bound.noted
  split_ifs
  · exact ⟨h.roles, by simpa only [update_of_ne d] using h.own, h.heard, h.passed⟩
  · exact ⟨h.roles, h.own, by simpa only [update_of_ne d] using h.heard, h.passed⟩
  · exact ⟨h.roles, h.own, h.heard, by simpa only [update_of_ne d] using h.passed⟩
  · exact h
theorem NotedAt.next {i s s' m m'} (h : NotedAt c ρ n cs C T keys fresh coins K i s m)
    (h' : NotedAt c ρ n cs C T keys fresh coins K (third i c) s' m') (le : s ≤ s') {N : List (Note (kem B))}
    (there : N[K (third i c)]? = some m') {z o : Bytes} (l : s = 1 ∨ s = 2 → (runDigest C T.1 c ρ keys fresh coins n cs).length = 64)
    (hz : s = 2 → z = before C T.1 c ρ keys fresh coins n cs 2) (ho : s < 9 → o = Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs s i) :
    NotedAt c ρ n cs C T keys fresh coins K i (s + 1) (Keygen.Bound.noted c N m i s z (some (K (third i c))) (some o)) := by
  unfold Keygen.Bound.noted
  split <;> rename_i zero
  · refine ⟨h.roles, fun _ => ?_, by omega, by omega⟩
    simp only [update_self, ho (by omega), zero, Keygen.Witness.shown, if_neg Nat.zero_ne_one, List.nil_append, reply_hello, Option.map_some]
    exact congrArg some (read_hello _ (Honest.hello_length i))
  split <;> rename_i one
  · refine ⟨h.roles, fun _ => h.own one.ge, fun _ => ?_, by omega⟩
    simp only [update_self, ho (by omega), one, Option.map_some, read_shown (l (.inl one))]
  by_cases two : s = 2
  · have r : read64 (z.drop 21) = read64 (runDigest C T.1 c ρ keys fresh coins n cs) := by
      rw [hz two]; exact read_shown (l (.inr two)) c
    rw [if_pos ⟨two, by rw [r]; exact h.heard two.ge, by rw [r, Option.bind_some, there]; exact h'.heard (by omega)⟩]
    exact ⟨h.roles, fun _ => h.own (by omega), fun _ => h.heard two.ge, fun _ => update_self ..⟩
  · rw [if_neg fun x => two x.1]
    exact ⟨h.roles, fun _ => h.own (by omega), fun _ => h.heard (by omega), fun _ => h.passed (by omega)⟩
variable (c ρ n cs C T keys fresh coins K) in
/-- The instances K hold the honest run, and no instance is opened. -/
def Crossing (sg : Party → ℕ) (w : Keygen.Bound.World B) : Prop := w.broke = false ∧ (∀ t ∈ w.runs, t.note.opened = fun _ => false) ∧
  ∃ v, Keygen.Witness.Reached C T.1 c ρ keys fresh coins n cs sg v ∧ ∀ i ≠ c, ∃ t, w.runs[K i]? = some t ∧ Alike t.toLinked v i ∧
    NotedAt c ρ n cs C T keys fresh coins K i (sg i) t.note
include W P t in
theorem cross_send (A : Honest.Agree (all C.toOutside T.1 c coins n cs) seeds) (Y : Keyed keys) (shut) (sg : Party → ℕ) (w : Keygen.Bound.World B) (i : Party) (hi : i ≠ c)
    (h : Crossing c ρ n cs C T keys fresh coins K sg w) (l : sg i ≤ 9) (m : sg i ≤ sg (third i c)) : ∃ o w',
    (call (R := Run.Reply) (.deliver (K i) i (if sg i = 2 then before C T.1 c ρ keys fresh coins n cs (sg i)
      else Honest.inputOf (wires C.toOutside T.1 c ρ fresh coins n cs) (sg i) i) (some (K (third i c))))).serve (runs C T c keys shut) w =
        pure (some o, w') ∧ Crossing c ρ n cs C T keys fresh coins K (update sg i (sg i + 1)) w' ∧
      (sg i < 9 → o = Keygen.Witness.shown C T.1 c ρ keys fresh coins n cs (sg i) i) ∧
      (sg i = 1 → (runDigest C T.1 c ρ keys fresh coins n cs).length = 64) := by
  obtain ⟨whole, shut', v, h, at'⟩ := h
  obtain ⟨n₁, n₂, -⟩ := Game.third_ne hi
  obtain ⟨u, eu, au, nu⟩ := at' i hi
  obtain ⟨u', eu', au', nu'⟩ := at' _ n₂
  obtain ⟨x, ph, e, go⟩ := call_met Keygen.bound W P t A Y h hi l
  generalize hz : (if sg i = 2 then before C T.1 c ρ keys fresh coins n cs (sg i)
    else Honest.inputOf (wires C.toOutside T.1 c ρ fresh coins n cs) (sg i) i) = z
  have short : ¬ (i = c ∨ 2 ^ 30 ≤ z.length) := by
    refine not_or.2 ⟨hi, not_le.2 ?_⟩
    rw [← hz]
    split <;> rename_i two
    · rw [two]; exact shown_short A Nat.one_lt_two (fun _ => h.long hi two) c
    · exact input_short A _ l i
  obtain ⟨o, v', eo, h', ho⟩ := go z ((u'.sent 1 (third i c)).getD []) (fun _ => by
      rw [← hz]
      split <;> rename_i two
      · rw [two]; rfl
      · rfl) fun two => by rw [au'.2.2.2.1 1, h.sent _ n₂ _ Nat.one_lt_two (by omega)]; rfl
  obtain ⟨t', et, same, rest⟩ := called_alike au eo
  have long (one : sg i = 1) := h'.long hi (by rw [update_self, one])
  have lt : K i < w.runs.length := (List.getElem?_eq_some_iff.1 eu).1
  refine ⟨o, { w with runs := w.runs.set (K i) ⟨t', Keygen.Bound.noted c (w.runs.map (·.note)) u.note i (sg i) z
    (some (K (third i c))) (some o)⟩ }, ?_, ⟨whole, fun r hr => ?_, v', h', fun j hj => ?_⟩, ho, long⟩
  · rw [serve_call]
    simp only [runs, Keygen.Bound.host, eu, au.2.2.1.trans ph, short, if_false, e, Option.bind_some, eu', et]
  · rcases List.mem_or_eq_of_mem_set hr with hr | rfl
    · exact shut' r hr
    · refine Eq.trans ?_ (shut' u (List.mem_of_getElem? eu))
      unfold Keygen.Bound.noted
      split_ifs <;> rfl
  by_cases a : j = i
  · subst a
    rw [update_self]
    exact ⟨_, List.getElem?_set_self lt, same, nu.next nu' m (by rw [List.getElem?_map, eu']; rfl)
      (fun x => x.elim long (h.long hj)) (fun two => by rw [← hz, if_pos two, two]) ho⟩
  obtain rfl : j = third i c := (honest_cases hi hj).resolve_left a
  rw [update_of_ne a]
  by_cases b : K i = K (third i c)
  · obtain rfl : u = u' := Option.some.inj (eu.symm.trans (b ▸ eu'))
    exact ⟨_, by rw [← b]; exact List.getElem?_set_self lt, (rest _ a).1.trans (au'.trans (rest _ a).2.symm), nu'.other a ..⟩
  · exact ⟨u', (List.getElem?_set_ne b).trans eu', au'.trans (rest _ a).2.symm, nu'⟩
end Parts
/-- The draws of the instances K, from the draws of two runs. -/
def pick {α : Type} (K : Party → ℕ) (a b : Party → α) : Party → α := fun i => if K i = 0 then a i else b i
include W P t k Y in
theorem cross_eq (j : ℕ) (two : ∀ i, runOf c j i < 2) (shut) : ∃ (last : _ → _ → _ → _ → Bytes) (w : _ → _ → _ → _ → Keygen.Bound.World B),
    (crossRun c ρ n cs j).serve (runs C T c keys shut) ⟨[], false⟩ =
      (sample (unif (Party → Str32)) >>= fun f => sample (unif (Party → Party → (kem B).Coins)) >>= fun a =>
        sample (unif (Party → Str32)) >>= fun f' => sample (unif (Party → Party → (kem B).Coins)) >>= fun a' =>
          pure (last f a f' a', w f a f' a')) ∧
    ∀ f a f' a', ∃ sg, Crossing c ρ n cs C T keys (pick (runOf c j) f f') (pick (runOf c j) a a') (runOf c j) sg (w f a f' a') ∧
      ∀ i ≠ c, sg i = 10 := by
  obtain ⟨x, e, h⟩ := started W C.toOutside T.1 (Classical.arbitrary (Prf B)) c ρ P
  rw [← Keygen.Linked.start_eq C _ _ _ Y.2 ρ] at e
  let new (f a) : Keygen.Bound.Table B := ⟨⟨⟨ρ, f, a, fun i => .live (x f a i), fun _ _ => none⟩, fun _ => none⟩, ρ, fun _ => none,
    fun _ => none, fun _ _ => default, fun _ => none, fun _ => none, fun _ => false⟩
  have first (f a f' a') : Crossing c ρ n cs C T keys (pick (runOf c j) f f') (pick (runOf c j) a a') (runOf c j) (fun _ => 0)
      ⟨[new f a, new f' a'], false⟩ := by
    refine ⟨rfl, by simp [new], ⟨⟨ρ, pick (runOf c j) f f', pick (runOf c j) a a',
      pick (runOf c j) (fun i => .live (x f a i)) fun i => .live (x f' a' i), fun _ _ => none⟩, fun _ => none⟩,
      ⟨⟨rfl, rfl, rfl⟩, fun i hi => ⟨.init i ρ (pick (runOf c j) f f' i), ?_, fit_init .., ?_⟩,
        fun _ _ _ _ l => absurd l (Nat.not_lt_zero _), fun _ _ e => nomatch e⟩, fun i _ => ?_⟩
    · show _ = PState.init i ρ (update (pick (runOf c j) f f') c n i); rw [update_of_ne hi]
    · rw [if_pos (Nat.zero_le 9)]
      by_cases z : runOf c j i = 0
      · rw [show pick (runOf c j) f f' i = f i from if_pos z, show pick (runOf c j) a a' i = a i from if_pos z]
        exact ⟨_, if_pos z, h f a i⟩
      · rw [show pick (runOf c j) f f' i = f' i from if_neg z, show pick (runOf c j) a a' i = a' i from if_neg z]
        exact ⟨_, if_neg z, h f' a' i⟩
    · have := two i
      by_cases z : runOf c j i = 0
      · exact ⟨new f a, by rw [z]; rfl, by simp only [Alike, pick, if_pos z, new, implies_true, and_self], rfl, nofun, nofun, nofun⟩
      · exact ⟨new f' a', by rw [show runOf c j i = 1 by omega]; rfl, by simp only [Alike, pick, if_neg z, new, implies_true, and_self],
          rfl, nofun, nofun, nofun⟩
  have run (f a f' a') := bears_run (agrees k) (unrefused cs C.toOutside T.1 c n P t (pick (runOf c j) f f') (pick (runOf c j) a a'))
    (runs C T c keys shut) (fun z => call (R := Run.Reply) (.oracle z)) (fun _ _ => serve_call ..)
    (fun r i x last => call (R := Run.Reply) (.deliver (runOf c j i) i (if r = 2 then last else x) (some (runOf c j (third i c))))) _
    (cross_send W P t (agrees k) Y shut) 10 0 le_rfl (fun _ => 0) _ (.init c ρ n) (first f a f' a') (fun _ _ => rfl)
    (by show _ = PState.init c ρ (update (pick (runOf c j) f f') c n c); rw [update_self]) (fit_init ..) [[], [], []] [] fun _ => ⟨rfl, rfl⟩
  choose sg w last r g s _ using run
  refine ⟨last, w, ?_, fun f a f' a' => ⟨_, g f a f' a', s f a f' a'⟩⟩
  unfold crossRun
  simp only [serve_seq, serve_call, runs, Keygen.Bound.host, e, _root_.map_bind, LawfulMonad.bind_assoc, map_pure, pure_bind]
  exact congrArg _ (funext fun f => congrArg _ (funext fun a => congrArg _ (funext fun f' => congrArg _ (funext fun a' => r f a f' a'))))
/-- At the end the pair counts, and its instances hold shares of the key that the records give. -/
theorem Crossing.ended {fresh coins j sg w} (h : Crossing c ρ n cs C T keys fresh coins (runOf c j) sg w)
    (A : Honest.Agree (all C.toOutside T.1 c coins n cs) seeds) (s : ∀ i ≠ c, sg i = 10) :
    w.broke = false ∧ Nunatak.Whole.Bound.Wins c (j, True) (w.runs.map (·.note)) ∧
      ∃ u ∈ kept w.plain (runOf c j (c + 1)) (c + 1), ∃ v ∈ kept w.plain (runOf c j (c + 2)) (c + 2),
        let K := Joined.Witness.keyAt B (Joined.Witness.session c ρ n cs C.toOutside T fresh coins)
        OneKey c u v K ∧ Joined.Witness.Made C.toOutside T K (c + 1) u ∧ Joined.Witness.Made C.toOutside T K (c + 2) v := by
  obtain ⟨whole, shut, z, h, at'⟩ := h
  obtain ⟨c₁, c₂, -⟩ := Joined.Witness.near c
  obtain ⟨st, a⟩ := Honest.reached (ρ := ρ) (fresh := update fresh c n) A le_rfl c
  obtain ⟨st', -, a'⟩ := a.step A le_rfl _ fun r e => by rw [show r = 8 by omega]
  obtain ⟨-, x, hx, y, hy, one, -, m₁, m₂⟩ := Joined.Witness.ended_at (C := C.toOutside) (z := z.toTable) a' fun i hi => s i hi ▸ h.phase i hi
  have same (i) (hi : i ≠ c) : kept w.plain (runOf c j i) i = kept ⟨[z.toTable], false⟩ 0 i := by
    obtain ⟨t, e, b, -⟩ := at' i hi
    simp only [kept, Keygen.Bound.World.plain, List.getElem?_map, e, Option.map_some, Option.bind_some, List.getElem?_cons_zero]
    rw [show t.phase i = z.phase i from b.2.2.1]
  refine ⟨whole, ?_, x, same _ c₁ ▸ hx, y, same _ c₂ ▸ hy, one, m₁, m₂⟩
  obtain ⟨t, e, -, m⟩ := at' _ c₁
  refine ⟨trivial, c + 1, t.note, by rw [List.getElem?_map, e]; rfl, m.passed (by rw [s _ c₁]; omega), ?_, fun a n' _ e' => ?_⟩
  · rw [shut t (List.mem_of_getElem? e)]; nofun
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_of_getElem? e')
    rw [shut r hr]; nofun

/-! ## The counts -/

theorem thinks_calls {o : Run B → Bool} {a : ℕ} (h : ∀ z, (o (.oracle z)).toNat ≤ a) (st x) :
    (thinks cs (fun z => call (R := Run.Reply) (.oracle z)) st x).Calls o (a * 224) := by
  have ask {α : Type} {p : Program B α} {m} (hp : p.run.Calls Nunatak.Engine.Keygen.Sound.isOracle m) :
      (asked (Yb := Unit) cs p).Calls (· matches .oracle _) m := by
    rw [← one_mul m]
    exact hp.via fun y => by cases y <;> first | exact .call_one _ | trivial
  refine Prog.Calls.via (o := (· matches .oracle _)) (fun m => ?_) (.bind_le (b := 216) (ask (Nunatak.Engine.Keygen.Bind.heads_calls ..))
    (fun _ => .bind_le (b := 208) (ask (Nunatak.Engine.Keygen.Bind.heads_calls ..)) (fun _ => .bind_le
      (ask (Nunatak.Engine.Keygen.Bind.heads_calls ..)) (fun _ => ask (Nunatak.Engine.Keygen.Sound.step_calls ..))
      le_rfl) le_rfl) le_rfl)
  cases m with
  | oracle z => exact (Prog.Calls.call _).mono ((h z).trans (mul_one a).ge)
  | _ => trivial
theorem cross_calls {o : Run B → Bool} {s d a : ℕ} (hs : (o (.start ρ)).toNat ≤ s) (hd : ∀ k i z src, (o (.deliver k i z src)).toNat ≤ d)
    (h : ∀ z, (o (.oracle z)).toNat ≤ a) (j) : (crossRun c ρ n cs j).Calls o (2 * s + 10 * (2 * d + a * 224)) := by
  have rounds (m r st ins last) : (bears (fun r i x last => call (R := Run.Reply)
      (.deliver (runOf c j i) i (if r = 2 then last else x) (some (runOf c j (third i c)))))
      (thinks cs fun z => call (R := Run.Reply) (.oracle z)) c ρ m r st ins last).Calls o (m * (2 * d + a * 224)) := by
    induction m generalizing r st ins last with
    | zero => trivial
    | succ m ih =>
      refine .bind_le (b := d + (a * 224 + m * (2 * d + a * 224))) ((Prog.Calls.call _).mono (hd ..)) (fun _ => .bind_le
        ((Prog.Calls.call _).mono (hd ..)) (fun _ => .bind_le (thinks_calls h ..) (fun y => ?_) le_rfl) le_rfl) (le_of_eq (by ring))
      cases y
      exacts [trivial, ih ..]
  exact .bind_le (b := s + 10 * (2 * d + a * 224)) ((Prog.Calls.call _).mono hs) (fun _ => .bind_le ((Prog.Calls.call _).mono hs) (fun _ => rounds ..) le_rfl)
    (le_of_eq (by ring))

end Refine.Nunatak.Joined.Bound.Witness
