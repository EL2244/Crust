import Small.LiftReady
import Small.Ends
import Runs.Carry
import Runs.PermStmt
import Sponge.Keccak
/-! Runs of the small machine are runs on the model. -/
open MlDsa
namespace Small.Bridge.Lift
open Lang Processor Sim Isa Classical

variable {T : Small.Target} {V : View} {c : Processor.Call} {n : Nat} {s t : Small.State} {σ : Core.State}
section
variable (V c n) (special : Core.State → Prop) (move : Core.State → Option (Events × Core.State))
noncomputable def plain (σ : Core.State) : Option Core.State := if special σ then none else (c.step σ).map (·.2)
/-- What the next function outside the code leaves, and the state after it. -/
noncomputable def junk (s : Small.State) : Small.State :=
  let σ := first (plain c special) s.ghost
  abs V n (c.junk σ) 0 ((move σ).elim σ (·.2))
end
theorem follow (S : Set T V c n) {special move} {move' : Small.State → Option (Events × Small.State)}
    (h1 : ¬ special σ → move σ = c.step σ ∧ move' s = (down T V c (junk V c n special move)).step s)
    (h2 : special σ → ∀ g, junk V c n special move s = abs V n (c.junk σ) 0 g → ∀ l t, move' s = some (l, t) →
      ∃ τ, move σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = g)
    (I : Inv V c n s σ) (r : Reach (plain c special) s.ghost σ) {l} (e : move' s = some (l, t)) :
    ∃ τ, move σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ Reach (plain c special) t.ghost τ := by
  by_cases k : special σ
  · obtain ⟨τ, a, b, g⟩ := h2 k _ (by rw [junk, r.first (if_pos k)]) l t e
    exact ⟨τ, a, b, by rw [g, a]; exact .refl _⟩
  · obtain ⟨τ, a, b, g⟩ := step S I ((h1 k).2 ▸ e)
    exact ⟨τ, (h1 k).1 ▸ a, b, g ▸ r.snoc (by rw [plain, if_neg k, a]; rfl)⟩
theorem calm_tail {l r : Events} (n : r ≠ []) (h : (l ++ r).getLast? ≠ some .fault) : r.getLast? ≠ some .fault := by
  obtain ⟨y, x, rfl⟩ := (List.eq_nil_or_concat r).resolve_left n
  simpa using h
theorem last_ne (d : Small.Call) (s) : d.last s ≠ [] := by unfold Small.Call.last; split <;> exact List.cons_ne_nil _ _

def Hooked (c : Processor.Call) (σ : Core.State) : Prop := ((c.P.shell.drop 1).idxOf? σ.rip.toNat).isSome ∨
  (c.I.hooks.lookup (σ.rip.toNat - c.P.code)).isSome ∧ c.ideal ∧ c.P.code ≤ σ.rip.toNat
theorem runs_ne {d : Small.Call} {O u} (h : d.Runs O s u) : u ≠ [] := by
  induction h with
  | back => exact last_ne _ _
  | stuck => exact List.cons_ne_nil _ _
  | step _ _ _ ih => exact fun e => ih (List.append_eq_nil_iff.1 e).2
theorem next (S : Set T V c n) {O l} (I : Inv V c n s σ) (R : Reach (plain c (Hooked c)) s.ghost σ)
    (b : (down T V c (junk V c n (Hooked c) (c.move O))).move O s = some (l, t)) :
    ∃ τ, c.move O σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ Reach (plain c (Hooked c)) t.ghost τ := by
  refine follow S (move := c.move O) (move' := (down T V c (junk V c n (Hooked c) (c.move O))).move O) (fun k => ?_) (fun k g j l t e => ?_) I R b
  all_goals
    clear b
    first | revert k j e | revert k
    generalize junk V c n (Hooked c) (c.move O) = J
    unfold Small.Call.move Processor.Call.move Hooked
    simp only [down_eq, I.ip]
    generalize (c.P.shell.drop 1).idxOf? σ.rip.toNat = p
    generalize hq : c.I.hooks.lookup (σ.rip.toNat - c.P.code) = q
    first | intro k j e | intro k
  · match p, q with
    | some _, _ => exact absurd (.inl rfl) k
    | none, none => exact ⟨rfl, rfl⟩
    | none, some (d, j) => exact ⟨if_neg fun w => k (.inr ⟨rfl, w⟩), if_neg fun w => k (.inr ⟨rfl, w⟩)⟩
  · match p, q with
    | some _, _ => exact out S I j e
    | none, none => simp at k
    | none, some (d, i) =>
      have w := (k.resolve_left nofun).2
      obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 hq
      dsimp only at e ⊢
      rw [if_pos w] at e ⊢
      exact hash S I j (S.hooks (σ.rip.toNat - c.P.code, d, i) (by simp [m])) e
theorem runs (S : Set T V c n) {O u} (h : (down T V c (junk V c n (Hooked c) (c.move O))).Runs O s u) (hu : u.getLast? ≠ some .fault) :
    ∀ σ, Inv V c n s σ → Reach (plain c (Hooked c)) s.ghost σ → c.Runs O σ (u.map (map T V c)) := by
  induction h with
  | back a => exact fun σ I _ => last S I (fun e => hu (by rw [e]; rfl)) ▸ .back (I.ip ▸ a)
  | stuck => exact absurd rfl hu
  | @step s t l r a b h ih =>
    intro σ I R
    obtain ⟨τ, x, y, z⟩ := next S I R b
    rw [List.map_append]; exact .step (I.ip ▸ a) x (ih (calm_tail (runs_ne h) hu) τ y z)

def Placed (c : Processor.Call) (k : Nat) (σ : Core.State) : Prop := ((c.P.shell.drop 1).idxOf? σ.rip.toNat).isSome ∨ σ.rip.toNat = c.P.code + k
theorem runsOn_ne {d : Small.Call} {k π u} (h : d.RunsOn k π s u) : u ≠ [] := by
  induction h with
  | back => exact last_ne _ _
  | stuck => exact List.cons_ne_nil _ _
  | step _ _ _ ih => exact fun e => ih (List.append_eq_nil_iff.1 e).2
theorem runsOn (S : Set T V c n) {k π u} (h : (down T V c (junk V c n (Placed c k) (c.moveOn k π))).RunsOn k π s u) (hu : u.getLast? ≠ some .fault) :
    ∀ σ, Inv V c n s σ → Reach (plain c (Placed c k)) s.ghost σ → c.RunsOn k π σ (u.map (map T V c)) := by
  induction h with
  | back a => exact fun σ I _ => last S I (fun e => hu (by rw [e]; rfl)) ▸ .back (I.ip ▸ a)
  | stuck => exact absurd rfl hu
  | @step s t l r a b h ih =>
    intro σ I R
    refine (follow S (move := c.moveOn k π) (move' := (down T V c (junk V c n (Placed c k) (c.moveOn k π))).moveOn k π) (fun w => ?_) (fun w g j l t e => ?_) I R b).elim
      fun τ ⟨x, y, z⟩ => ?_
    rotate_left 2
    · rw [List.map_append]; exact .step (I.ip ▸ a) x (ih (calm_tail (runsOn_ne h) hu) τ y z)
    all_goals
      clear ih h b a hu
      first | revert w j e | revert w
      generalize junk V c n (Placed c k) (c.moveOn k π) = J
      unfold Small.Call.moveOn Processor.Call.moveOn Placed
      simp only [down_eq, I.ip]
      generalize (c.P.shell.drop 1).idxOf? σ.rip.toNat = p
      first | intro w j e | intro w
    · match p with
      | some _ => exact absurd (.inl rfl) w
      | none => exact ⟨if_neg fun v => w (.inr v), if_neg fun v => w (.inr v)⟩
    · match p with
      | some _ => exact out S I j e
      | none =>
        have w := w.resolve_left nofun
        dsimp only at e ⊢
        rw [if_pos w] at e ⊢
        exact permute S I j e

theorem ideal_free {d : Small.Call} {k π u} (i) (h : d.RunsOn k π s u) : Small.Call.RunsOn { d with ideal := i } k π s u := by
  induction h with
  | back a => exact .back a
  | stuck a b => exact .stuck a b
  | step a b _ ih => exact .step a b ih

/-! ### Leakage in the place of calls -/
theorem feed_after (f) (F : Tr) (u : Events) : ((after f F).feed u).1 = ((F.feed u).1).map (up f) := by
  fun_induction Tr.feed F u with
  | case1 u => rw [after, feed_done]; rfl
  | case2 l k u _ ih => rw [after, feed_put, ih]; rfl
  | case3 k => rfl
  | case4 k l u ih => exact ih
  | case5 k x u h _ ih =>
    rw [after, feed_mark _ h, List.map_cons, ← ih]
    cases x <;> first | rfl | exact absurd rfl (h _)
theorem noLeak_up (f) (u : Events) : noLeak (u.map (up f)) = noLeak u := by
  induction u with
  | nil => rfl
  | cons x u ih => cases x <;> simp_all [noLeak, up, Ev.isLeak]
theorem calm_last {u : Events} (h : Ev.fault ∉ u) : u.getLast? ≠ some .fault := fun e => h (List.mem_of_getLast? e)
/-- What single moves show. -/
theorem step_shape {d : Small.Call} {l} (e : d.step s = some (l, t)) : ∃ x y, l = [.leak (x :: y)] := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e; exact ⟨_, _, rfl⟩
theorem out_shape {d : Small.Call} {k l} (e : d.out k s = some (l, t)) : ∃ x y z, l = [.leak (x :: y), z] ∧ z.isLeak = false := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e
  · cases e; exact ⟨_, _, _, rfl, rfl⟩
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    cases e; exact ⟨_, _, _, rfl, rfl⟩
def Opens (u : Events) : Prop := ∀ d p k t, u ≠ .hash d p k :: t
theorem replace_one {G x} {r : Events} (h : Opens r) : replace G (x :: r) = x :: replace G r := by
  rw [replace]; intro l d p k t _ e; exact h _ _ _ _ e
theorem Opens.map {f} {r : Events} (h : Opens r) : Opens (r.map (up f)) := fun d p k t e => by
  match r, h with
  | x :: r, h => cases x <;> cases e; exact h _ _ _ _ rfl
theorem replace_up {d : Small.Call} {O u ops} (G) (hk : ∀ h ∈ d.I.hooks, h.2.2 < 30 ∧ hook d.I.hooks h.2.1 (2 * h.2.2 + 7) = h.1) (h : d.Runs O s u) :
    (replace G u).map (up (lifted V ops d.P.code)) = replace (hashes V ops d.I.hooks G) (u.map (up (lifted V ops d.P.code))) ∧ Opens u := by
  induction h with
  | back => unfold Small.Call.last; split <;> exact ⟨rfl, nofun⟩
  | stuck => exact ⟨rfl, nofun⟩
  | @step s t l r _ b _ ih =>
    have one : d.step s = some (l, t) → (replace G (l ++ r)).map (up (lifted V ops d.P.code)) =
        replace (hashes V ops d.I.hooks G) ((l ++ r).map (up (lifted V ops d.P.code))) ∧ Opens (l ++ r) := fun e => by
      obtain ⟨x, y, rfl⟩ := step_shape e
      exact ⟨by rw [List.singleton_append, replace_one ih.2, List.map_cons, List.map_cons, replace_one ih.2.map, ih.1], nofun⟩
    unfold Small.Call.move at b
    split at b
    · obtain ⟨x, y, z, rfl, q⟩ := out_shape b
      have o : Opens (z :: r) := fun _ _ _ _ e => by cases e; cases q
      refine ⟨?_, nofun⟩
      rw [List.cons_append, List.singleton_append, replace_one o, replace_one ih.2, List.map_cons, List.map_cons, List.map_cons, replace_one o.map,
        List.map_cons, replace_one ih.2.map, ih.1]
    · next j k _ hq =>
      split at b
      · next w =>
        obtain ⟨p, v, -, -, -, rfl, -⟩ := hash_parts b
        obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 hq
        have a : k < 30 ∧ hook d.I.hooks j (2 * k + 7) = s.ip - d.P.code := hk (s.ip - d.P.code, j, k) (by simp [m])
        refine ⟨?_, nofun⟩
        generalize hx : List.map _ (List.range (2 * k + 2)) = x
        have z : x.length = 2 * k + 2 := by rw [← hx]; simp
        simp only [List.cons_append, List.nil_append, replace, List.map_cons, up, List.map_append, List.map_map]
        rw [lifted_same (by simp; omega), ih.1, hashes, List.map_map, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
          List.length_cons, z, show 2 * k + 2 + 1 + 1 + 1 + 1 + 1 = 2 * k + 7 by omega, a.2, List.headD_cons, Nat.sub_sub_self w.2]
        rfl
      · exact one b
    · exact one b
theorem lifted_ne (hV : V.T.seen ≠ []) (ops code x y) : lifted V ops code (x :: y) ≠ [] := by
  rw [lifted.eq_def]
  (repeat' split) <;> simp_all [seen, Mop.shows]
theorem fill_one {G x} {r : Events} (h : x ≠ .leak []) : fill G (x :: r) = x :: fill G r := by
  rw [fill]; intro l t e _; exact h e
theorem fill_up (hV : V.T.seen ≠ []) {d : Small.Call} {k π u ops} (G) (h : d.RunsOn k π s u) :
    (fill G u).map (up (lifted V ops d.P.code)) = fill (permutes V ops k G) (u.map (up (lifted V ops d.P.code))) := by
  have ne : ∀ x y, up (lifted V ops d.P.code) (.leak (x :: y)) ≠ .leak [] := fun x y e => lifted_ne hV _ _ x y (Ev.leak.inj e)
  have single : ∀ G (x : Ev), fill G [x] = [x] := fun G x => by rw [fill, fill]; nofun
  induction h with
  | back => unfold Small.Call.last; split <;> rw [single, List.map_cons, List.map_nil, single]
  | stuck => rfl
  | @step s t l r _ b _ ih =>
    unfold Small.Call.moveOn at b
    split at b
    · obtain ⟨x, y, z, rfl, q⟩ := out_shape b
      have o : z ≠ .leak [] ∧ up (lifted V ops d.P.code) z ≠ .leak [] := by cases z <;> first | (cases q; done) | simp [up]
      rw [List.cons_append, List.singleton_append, fill_one (x := .leak (x :: y)) nofun, fill_one o.1, List.map_cons, List.map_cons, List.map_cons, List.map_cons,
        fill_one (ne _ _), fill_one o.2, ih]
    · split at b
      · next w =>
        obtain ⟨_, -, b⟩ := Option.bind_eq_some_iff.1 b
        obtain ⟨_, -, b⟩ := Option.bind_eq_some_iff.1 b
        cases b
        simp only [List.cons_append, List.nil_append, fill, List.map_cons, up, List.map_append, List.map_map]
        rw [lifted_same (l := _ :: _) (by simp), show lifted V ops d.P.code [] = [] from rfl, fill, ih, permutes, List.map_map, List.headD_cons, w,
          Nat.add_sub_cancel]
        rfl
      · obtain ⟨x, y, rfl⟩ := step_shape b
        rw [List.singleton_append, fill_one (x := .leak (x :: y)) nofun, List.map_cons, List.map_cons, fill_one (ne _ _), ih]

/-! ### Binaries -/
variable {ε : Type} {B : Processor.Binary ε} {code : ε → Proc} {F : ε → Small.Place → Tr} {G : Dom → List Nat → List (List Nat)} {k : Nat}
/-- The binary B for the small machine. -/
def binary (T : Small.Target) (B : Processor.Binary ε) : Small.Binary ε := ⟨T, B.I, B.entry⟩
structure Fine (T : Small.Target) (V : View) (B : Processor.Binary ε) : Prop where
  pair : Pair T V
  target : B.T = V.T
  stack : 2 ≤ B.I.stack
  hooks : ∀ h ∈ B.I.hooks, h.2.2 < 30 ∧ hook B.I.hooks h.2.1 (2 * h.2.2 + 7) = h.1
theorem room : ∃ n, n + 2 ^ 33 = 2 ^ 64 := ⟨2 ^ 64 - 2 ^ 33, by decide⟩
variable (f : Fine T V B) {e : ε} {P : Processor.Place} {ins : List Bytes} {j : Core.State → Core.State} {i : Bool}
include f
/-- A start of the small machine for every leftover, and leftovers under which its runs are runs on the model. -/
theorem start (r : (B.call code e P ins j i).Ready σ ins) : ∃ s, (∀ J i', ((binary T B).call code e (place V P) ins J i').Ready s ins) ∧
    (∀ O i', ∃ J, ∀ u, ((binary T B).call code e (place V P) ins J i').Runs O s u → u.getLast? ≠ some .fault →
      (B.call code e P ins j i').Runs O σ (u.map (up (lifted V (op T B.I.bytes.toArray) P.code)))) ∧
    ∀ k π i', ∃ J, ∀ u, ((binary T B).call code e (place V P) ins J i').RunsOn k π s u → u.getLast? ≠ some .fault →
      (B.call code e P ins j i').RunsOn k π σ (u.map (up (lifted V (op T B.I.bytes.toArray) P.code))) := by
  obtain ⟨n, hn⟩ := room
  have S : ∀ i', Set T V (B.call code e P ins j i') n := fun i' => set_of f.pair f.target { r with } hn f.stack fun h m => (f.hooks h m).1
  have R := fun i' J => ready_down (J := J) (S i') { r with } hn
  exact ⟨abs V n σ 0 σ, fun J i' => (R i' J).1, fun O i' => ⟨_, fun u h a => runs (S i') h a σ (R i' id).2 (.refl _)⟩,
    fun k π i' => ⟨_, fun u h a => runsOn (S i') h a σ (R i' id).2 (.refl _)⟩⟩
theorem implements (h : Small.Ends.Implements (binary T B) code F) : Processor.Ends.Implements B code (shows V (op T B.I.bytes.toArray) F) :=
  fun e P ins j σ O r n => by
  obtain ⟨s, a, b, -⟩ := start f r
  obtain ⟨J, b⟩ := b O true
  obtain ⟨u, x, y, z⟩ := h e _ ins J s O (a ..) n
  exact ⟨_, b u x (calm_last (calm_of y n)), (noLeak_up ..).trans y, by rw [shows, feed_after, ← z]⟩
theorem real (h : Small.Ends.Implements (binary T B) code F) (g : Small.Ends.Real (binary T B) code G) :
    Processor.Ends.Real B code (hashes V (op T B.I.bytes.toArray) B.I.hooks G) := fun e P ins j σ O r n => by
  obtain ⟨s, a, b, -⟩ := start f r
  obtain ⟨J, b0⟩ := b O false
  obtain ⟨J', b1⟩ := b keccakOracle true
  obtain ⟨u, v, x, y, rfl⟩ := g e _ ins J s O (a ..) n
  obtain ⟨_, p, q, rfl⟩ := h e _ ins J s _ (a ..) n
  obtain ⟨_, p', -, rfl⟩ := h e _ ins J' s _ (a ..) n
  cases y.unique p
  exact ⟨_, _, b0 _ x (calm_last (calm_of ((noLeak_replace ..).trans q) n)), b1 _ p' (calm_last (calm_of q n)), (replace_up G f.hooks p).1⟩
theorem wipes (h : Small.Ends.Wipes (binary T B) code) : Processor.Ends.Wipes B code := fun e P ins j σ O r n => by
  obtain ⟨s, a, b, -⟩ := start f r
  obtain ⟨J, b⟩ := b O false
  obtain ⟨u, x, y⟩ := h e _ ins J s O (a ..) n
  refine ⟨_, b u x (by rw [y]; nofun), ?_⟩
  rw [List.getLast?_map, y]
  refine congrArg (fun x => some (Ev.leak x)) (clean (c := B.call code e P ins j false) (J := J) f.pair.fits f.target f.stack ?_)
  have a := r.ranges.2.2 _ List.mem_cons_self
  have := r.stack.1
  simp only [Processor.Call.rights] at a; omega
theorem sponged (h : Small.Ends.Implements (binary T B) code F) (g : Small.Ends.Sponged (binary T B) code k G) :
    Processor.Ends.Sponged k B code (hashes V (op T B.I.bytes.toArray) B.I.hooks G) := fun π e P ins j σ r n => by
  obtain ⟨s, a, b, b'⟩ := start f r
  obtain ⟨J, b0⟩ := b' k π true
  obtain ⟨J', b1⟩ := b (Sponge.sponge π) true
  obtain ⟨u, v, x, y, rfl⟩ := g π e _ ins J s (a ..) n
  obtain ⟨_, p, q, rfl⟩ := h e _ ins J s _ (a ..) n
  obtain ⟨_, p', -, rfl⟩ := h e _ ins J' s _ (a ..) n
  cases y.unique p
  exact ⟨_, _, b0 _ x (calm_last (calm_of ((noLeak_replace ..).trans q) n)), b1 _ p' (calm_last (calm_of q n)), (replace_up G f.hooks p).1⟩
theorem permuted {K} (h : Small.Ends.Implements (binary T B) code F) (g : Small.Ends.Sponged (binary T B) code k G)
    (w : Small.Ends.Wipes (binary T B) code) (z : Small.Ends.Permutes (binary T B) code k K) :
    Processor.Ends.Permutes k B code (permutes V (op T B.I.bytes.toArray) k K) := fun e P ins j σ O r n => by
  obtain ⟨s, a, b, b'⟩ := start f r
  obtain ⟨J, b0⟩ := b O false
  obtain ⟨J', b1⟩ := b' k Sponge.keccakF false
  have n' := Sponge.sponge_keccak ▸ n
  have one : ∀ J, ((binary T B).call code e (place V P) ins J false).RunsOn k Sponge.keccakF s
      (replace G ((F e (place V P)).feed (trace (Sponge.sponge Sponge.keccakF) (code e) ins)).1) := fun J => by
    obtain ⟨_, v, x, y, rfl⟩ := g _ e _ ins J s (a ..) n'
    obtain ⟨_, p, -, rfl⟩ := h e _ ins J s _ (a ..) n'
    cases y.unique p
    exact ideal_free (d := (binary T B).call code e (place V P) ins J true) false x
  obtain ⟨u, v, x, y, rfl⟩ := z e _ ins J s O (a ..) n
  obtain ⟨_, x', q⟩ := w e _ ins J s O (a ..) n
  obtain ⟨_, -, q', rfl⟩ := h e _ ins J s _ (a ..) n'
  cases x.unique x'
  cases Small.Ends.unique y (one J)
  have hV : V.T.seen ≠ [] := by rcases f.pair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> nofun
  exact ⟨_, _, b0 _ x (by rw [q]; nofun), b1 _ (one J') (calm_last (calm_of ((noLeak_replace ..).trans q') n')), fill_up hV K y⟩
omit f in
theorem shell (p : Pair T V) (t : B.T = V.T) (he : ∀ e, (B.entry e).1 < 2 ^ 33) (h : ∃ H : Small.Shell ε, H.Ok (binary T B) code) :
    ∃ H : Processor.Shell ε, H.Ok B code := by
  obtain ⟨H, h⟩ := h
  obtain ⟨U, I, en⟩ := B
  cases t
  exact ⟨⟨fun e l => let P := H.place e l; ⟨P.code, P.io, P.work, P.arr, P.shell, P.back, locs P.regs⟩, fun e ins => conc (H.start e ins), fun _ _ => id⟩,
    fun e ins a b => ready_up p rfl (he e) (h e ins a b) ..⟩

end Small.Bridge.Lift
