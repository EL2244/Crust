import Small.LiftReady
import Small.TopRun
import MoulinBinary.Settle
import Processor.Run
import Processor.TrFacts
/-! Runs of the small machine are runs on the model. -/
namespace Small.Bridge.Lift
open Threshold Threshold.Processor Lang Sim Isa Classical
attribute [local irreducible] fuel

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

/-- The run from s has the events u and returns with the leakage w. -/
inductive Calm (d : Small.Call) (move : Small.State → Option (Events × Small.State)) : Small.State → Events → List Nat → Prop
  | back {s w} : s.ip = d.P.back → d.last s = [.leak w] → Calm d move s [] w
  | step {s t l u w} : s.ip ≠ d.P.back → move s = some (l, t) → Calm d move t u w → Calm d move s (l ++ u) w
theorem calm {d : Small.Call} {move} {R : Nat → Small.State → Events} (h0 : ∀ s, R 0 s = [.fault])
    (h1 : ∀ k s, R (k + 1) s = if s.ip = d.P.back then d.last s else match move s with | some (l, t) => l ++ R k t | none => [.fault]) (k : Nat) :
    ∀ s, Ev.fault ∉ R k s → ∃ u w, Calm d move s u w ∧ R k s = u ++ [.leak w] := by
  induction k with
  | zero => exact fun s h => absurd (h0 s ▸ List.mem_cons_self) h
  | succ k ih =>
    intro s h
    rw [h1] at h ⊢
    split at h
    · next a =>
      rw [if_pos a]
      have : ∃ w, d.last s = [.leak w] := by
        unfold Small.Call.last at h ⊢
        split at h
        · next q => exact ⟨_, if_pos q⟩
        · exact absurd List.mem_cons_self h
      obtain ⟨w, e⟩ := this
      exact ⟨[], w, .back a e, e⟩
    · next a =>
      rw [if_neg a]
      split at h
      · next l t e =>
        obtain ⟨u, w, x, y⟩ := ih t fun m => h (List.mem_append_right _ m)
        exact ⟨l ++ u, w, .step a e x, by rw [y, List.append_assoc]⟩
      · exact absurd List.mem_cons_self h
theorem ends (S : Set T V c n) {special move} {move' : Small.State → Option (Events × Small.State)}
    (h1 : ∀ s σ, s.ip = σ.rip.toNat → ¬ special σ → move σ = c.step σ ∧ move' s = (down T V c (junk V c n special move)).step s)
    (h2 : ∀ s σ, Inv V c n s σ → special σ → ∀ g, junk V c n special move s = abs V n (c.junk σ) 0 g → ∀ l t, move' s = some (l, t) →
      ∃ τ, move σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = g)
    {u w} (h : Calm (down T V c (junk V c n special move)) move' s u w) :
    ∀ σ, Inv V c n s σ → Reach (plain c special) s.ghost σ →
      c.Ends move σ ((u ++ [Ev.leak w]).map (map T V c)) ∧ 68 + (c.rights.write.tail.map (·.2)).sum ≤ w.length := by
  induction h with
  | @back s w a e =>
    refine fun σ I _ => ⟨by rw [List.nil_append, ← e, ← last S I (by rw [e]; nofun)]; exact .back (I.ip ▸ a), ?_⟩
    unfold Small.Call.last at e
    split at e
    case isFalse => cases e
    next q =>
    obtain ⟨f, fl⟩ := Option.isSome_iff_exists.1 q.1
    cases e
    have := S.stack.2
    have := I.rel.size.1
    rw [rights_eq S.fits S.target, fl]
    simp [Processor.Call.rights, List.length_flatMap, Small.bytes, Function.comp_def, down_eq]
    omega
  | step a b _ ih =>
    intro σ I R
    obtain ⟨τ, x, y, z⟩ := follow S (h1 _ σ I.ip) (h2 _ σ I) I R b
    refine ⟨?_, (ih τ y z).2⟩
    rw [List.append_assoc, List.map_append]; exact .step (I.ip ▸ a) x (ih τ y z).1

def Hooked (c : Processor.Call) (σ : Core.State) : Prop := ((c.P.caller.drop 1).idxOf? σ.rip.toNat).isSome ∨
  (c.I.hooks.lookup (σ.rip.toNat - c.P.code)).isSome ∧ c.ideal ∧ c.P.code ≤ σ.rip.toNat
theorem runs (S : Set T V c n) {O u w} {d} (hd : d = down T V c (junk V c n (Hooked c) (c.move O))) (h : Calm d (d.next O) s u w) :
    ∀ σ, Inv V c n s σ → Reach (plain c (Hooked c)) s.ghost σ →
      c.Ends (c.move O) σ ((u ++ [Ev.leak w]).map (map T V c)) ∧ 68 + (c.rights.write.tail.map (·.2)).sum ≤ w.length := by
  subst hd
  refine ends S (fun s σ ip k => ?_) (fun s σ I k g j l t e => ?_) h
  rotate_left; have ip := I.ip; rotate_left
  all_goals
    unfold Small.Call.next Processor.Call.move at *
    simp only [Hooked, down_eq, ip] at *
    generalize (c.P.caller.drop 1).idxOf? σ.rip.toNat = p at *
    generalize hq : c.I.hooks.lookup (σ.rip.toNat - c.P.code) = q at *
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
/-- What single moves show. -/
theorem step_shape {d : Small.Call} {l} (e : d.step s = some (l, t)) : ∃ x y, l = [.leak (x :: y)] := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  cases e; exact ⟨_, _, rfl⟩
theorem out_shape {d : Small.Call} {k l} (hd : ∀ j, d.durable j = true) (e : d.out k s = some (l, t)) : ∃ x y z, l = [.leak (x :: y), z] ∧ z.isLeak = false := by
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
  dsimp only at e
  split at e
  · cases e; exact ⟨_, _, _, rfl, rfl⟩
  · obtain ⟨_, -, e⟩ := Option.bind_eq_some_iff.1 e
    split at e
    · cases e; exact ⟨_, _, _, rfl, rfl⟩
    · simp only [hd, if_true] at e
      cases e; exact ⟨_, _, _, rfl, rfl⟩
def Opens (u : Events) : Prop := ∀ d p k t, u ≠ .hash d p k :: t
theorem replace_one {G x} {r : Events} (h : Opens r) : replace G (x :: r) = x :: replace G r := by
  rw [replace]; intro l d p k t _ e; exact h _ _ _ _ e
theorem Opens.map {f} {r : Events} (h : Opens r) : Opens (r.map (up f)) := fun d p k t e => by
  match r, h with
  | x :: r, h => cases x <;> cases e; exact h _ _ _ _ rfl
theorem replace_up {d : Small.Call} {O u w ops} (G) (x : List Nat) (hd : ∀ j, d.durable j = true) (hk : ∀ h ∈ d.I.hooks, h.2.2 < 30 ∧ hook d.I.hooks h.2.1 (2 * h.2.2 + 7) = h.1) (h : Calm d (d.next O) s u w) :
    (replace G (u ++ [.leak x])).map (up (lifted V ops d.P.code)) =
      replace (hashes V ops d.I.hooks G) ((u ++ [Ev.leak x]).map (up (lifted V ops d.P.code))) ∧ Opens (u ++ [.leak x]) := by
  induction h with
  | back => exact ⟨rfl, nofun⟩
  | @step s t l r _ _ b _ ih =>
    rw [List.append_assoc]
    generalize r ++ [Ev.leak x] = r at ih ⊢
    have one : d.step s = some (l, t) → (replace G (l ++ r)).map (up (lifted V ops d.P.code)) =
        replace (hashes V ops d.I.hooks G) ((l ++ r).map (up (lifted V ops d.P.code))) ∧ Opens (l ++ r) := fun e => by
      obtain ⟨x, y, rfl⟩ := step_shape e
      exact ⟨by rw [List.singleton_append, replace_one ih.2, List.map_cons, List.map_cons, replace_one ih.2.map, ih.1], nofun⟩
    unfold Small.Call.next at b
    split at b
    · obtain ⟨x, y, z, rfl, q⟩ := out_shape hd b
      have o : Opens (z :: r) := fun _ _ _ _ e => by cases e; cases q
      refine ⟨?_, nofun⟩
      rw [List.cons_append, List.singleton_append, replace_one o, replace_one ih.2, List.map_cons, List.map_cons, List.map_cons, replace_one o.map,
        List.map_cons, replace_one ih.2.map, ih.1]
    · next j k _ hq =>
      split at b
      · next w =>
        obtain ⟨p, v, -, -, -, rfl, -⟩ := hash_parts b
        obtain ⟨_, _, m, -⟩ := List.lookup_eq_some_iff.1 hq
        have a := hk (s.ip - d.P.code, j, k) (by simp [m])
        dsimp only at a
        refine ⟨?_, nofun⟩
        generalize hx : List.map _ (List.range (2 * k + 2)) = x
        have z : x.length = 2 * k + 2 := by rw [← hx]; simp
        simp only [List.cons_append, List.nil_append, replace, List.map_cons, up, List.map_append, List.map_map]
        rw [lifted_same (by simp; omega), ih.1, hashes, List.map_map, List.length_cons, List.length_cons, List.length_cons, List.length_cons,
          List.length_cons, z, show 2 * k + 2 + 1 + 1 + 1 + 1 + 1 = 2 * k + 7 by omega, a.2, List.headD_cons, Nat.sub_sub_self w.2]
        rfl
      · exact one b
    · exact one b

/-! ### The store at the end -/
theorem calm_settle (x : Store) (u : Events) (h : Ev.fault ∉ settle x u) : Ev.fault ∉ u := fun m => h <| by
  clear h
  fun_induction settle x u with
  | case1 => simp at m
  | case2 => exact List.mem_cons_self
  | case3 _ _ _ _ ih => exact List.mem_cons_of_mem _ (ih (by simpa using m))
  | case4 => exact List.mem_cons_self
  | case5 _ _ _ _ _ ih => exact (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih m)
  | case6 => exact m
theorem settled (x : Store) (u : Events) (w : List Nat) (h : Ev.fault ∉ settle x (u ++ [.leak w])) :
    Lengths x.1.length x.2.length u ∧ (final x u).1.length + (final x u).2.length = x.1.length + x.2.length ∧
      ∃ y, w = y ++ (final x u).1 ++ (final x u).2 := by
  induction u generalizing x with
  | nil =>
    refine ⟨nofun, rfl, w.take (w.length - (x.1.length + x.2.length)), ?_⟩
    change _ ∉ ite _ _ _ at h
    split at h
    · next q => rw [List.append_assoc, final, ← q, List.take_append_drop]
    · exact absurd List.mem_cons_self h
  | cons e u ih =>
    have other : (∀ y, e ≠ .commit y) → final x (e :: u) = final x u → Ev.fault ∉ settle x (u ++ [.leak w]) → _ := fun a b z =>
      (⟨fun y m => (ih x z).1 y ((List.mem_cons.1 m).resolve_left (a y).symm), b ▸ (ih x z).2⟩ : Lengths x.1.length x.2.length (e :: u) ∧
        (final x (e :: u)).1.length + (final x (e :: u)).2.length = x.1.length + x.2.length ∧ ∃ y, w = y ++ (final x (e :: u)).1 ++ (final x (e :: u)).2)
    cases e
    case commit y =>
      change _ ∉ ite _ _ _ at h
      split at h
      · next q =>
        obtain ⟨a, b, d⟩ := ih y fun m => h (List.mem_cons_of_mem _ m)
        rw [q.1, q.2] at a b
        exact ⟨fun z m => (List.mem_cons.1 m).elim (fun k => by cases k; exact q) (a z), b, d⟩
      · exact absurd List.mem_cons_self h
    case leak l => cases u <;> exact other nofun rfl fun m => h (List.mem_cons_of_mem _ m)
    all_goals exact other nofun rfl fun m => h (List.mem_cons_of_mem _ m)
theorem lifted_append (f : Fits T V) {ops code} {x : List Nat} (h : 67 < x.length) (y) : lifted V ops code (x ++ y) = lifted V ops code x ++ y := by
  rw [lifted.eq_def, if_pos (by simp; omega), lifted.eq_def, if_pos h, List.drop_append_of_le_length (by omega), List.drop_append_of_le_length (by omega),
    List.append_assoc]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (show 0 < x.length by omega), List.getElem?_append_left (show 1 < x.length by omega)]
  refine congrArg (· ++ _) (List.map_congr_left fun l m => ?_)
  split
  · rfl
  · next k =>
    have := (f.cuts l m k).1
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [List.length_drop]; omega)]
theorem settle_up (f : Fits T V) {ops code} {x : Store} {u : Events} {w : List Nat} (h : Ev.fault ∉ settle x (u ++ [.leak w]))
    (l : 68 + (x.1.length + x.2.length) ≤ w.length) :
    settle x ((u ++ [Ev.leak w]).map (up (lifted V ops code))) = (settle x (u ++ [.leak w])).map (up (lifted V ops code)) := by
  obtain ⟨a, b, y, rfl⟩ := settled x u w h
  simp only [List.length_append] at l
  rw [settle_ends _ _ a, List.map_append, List.map_append, List.map_singleton, List.map_singleton, up, up, List.append_assoc y, lifted_append f (by omega),
    ← List.append_assoc, ← final_congr (noLeak_up (lifted V ops code) u)]
  exact settle_ends _ _ (a.congr (noLeak_up ..)) _
theorem calm_of {u v : Events} (h : noLeak u = noLeak v) (n : Ev.fault ∉ v) : Ev.fault ∉ u := fun m =>
  n (List.mem_filter.1 (show _ ∈ noLeak v from h ▸ List.mem_filter.2 ⟨m, rfl⟩)).1

/-! ### Binaries -/
variable {ε : Type} {B : Processor.Binary ε} {code : ε → Proc} {bare : ε → Prop} {F : ε → Small.Place → List Nat → Tr}
/-- The binary B for the small machine. -/
def binary (T : Small.Target) (B : Processor.Binary ε) : Small.Binary ε := ⟨T, B.I, B.entry⟩
structure Fine (T : Small.Target) (V : View) (B : Processor.Binary ε) : Prop where
  pair : Pair T V
  target : B.T = V.T
  stack : 2 ≤ B.I.stack
  hooks : ∀ h ∈ B.I.hooks, h.2.2 < 30 ∧ hook B.I.hooks h.2.1 (2 * h.2.2 + 7) = h.1
theorem stores {ins : List Bytes} (r : c.Ready σ ins) : (c.rights.write.tail.map (·.2)).sum = (ins.getD 0 []).length + (ins.getD 1 []).length := by
  obtain ⟨a, b, -⟩ := r.lens
  simp only [Processor.Call.rights, a, List.tail_cons]
  generalize c.P.arr = l at b
  match l, b, ins with
  | _ :: _ :: _, _, [] | _ :: _ :: _, _, [_] | _ :: _ :: _, _, _ :: _ :: _ => simp
variable (f : Fine T V B) {e : ε} {P : Processor.Place} {ins : List Bytes} {j : Core.State → Core.State} {i : Bool}
include f
/-- One start of the small machine for all leftovers. -/
theorem start (r : (B.call code e P ins j i).Ready σ ins) : ∃ n s, s.ghost = σ ∧ ∀ i', Set T V (B.call code e P ins j i') n ∧
    Inv V (B.call code e P ins j i') n s σ ∧ ∀ J, ((binary T B).call code e (place V P) ins (fun _ => true) J i').Ready s ins := by
  obtain ⟨n, hn⟩ : ∃ n, n + 2 ^ 33 = 2 ^ 64 := ⟨2 ^ 64 - 2 ^ 33, by decide⟩
  have S : ∀ i', Set T V (B.call code e P ins j i') n := fun i' => set_of f.pair f.target { r with } hn f.stack fun h m => (f.hooks h m).1
  have R := fun i' J => ready_down (J := J) (S i') { r with } hn
  exact ⟨n, abs V n σ 0 σ, rfl, fun i' => ⟨S i', (R i' id).2, fun J => (R i' J).1⟩⟩
theorem events_calm {d : Small.Call} {O} (h : Ev.fault ∉ d.events O s) : ∃ u w, Calm d (d.next O) s u w ∧ d.events O s = u ++ [.leak w] :=
  calm (R := d.runs O) (fun _ => rfl) runs_succ fuel s h
/-- Leftovers under which the run of the small machine is the run on the model. -/
theorem events (r : (B.call code e P ins j i).Ready σ ins) (g : s.ghost = σ) (S : Set T V (B.call code e P ins j i) n)
    (I : Inv V (B.call code e P ins j i) n s σ) (O) : ∃ J, let d := (binary T B).call code e (place V P) ins (fun _ => true) J i
      Ev.fault ∉ (binary T B).kept code e (place V P) ins J i O s →
      (B.call code e P ins j i).events O σ = (d.events O s).map (up (lifted V (op T B.I.bytes.toArray) P.code)) ∧
      B.kept code e P ins j i O σ = ((binary T B).kept code e (place V P) ins J i O s).map (up (lifted V (op T B.I.bytes.toArray) P.code)) := by
  refine ⟨junk V (B.call code e P ins j i) n (Hooked (B.call code e P ins j i)) ((B.call code e P ins j i).move O), fun h => ?_⟩
  obtain ⟨u, w, a, b⟩ := events_calm f (calm_settle _ _ h)
  obtain ⟨x, y⟩ := runs S rfl a σ I (g ▸ .refl _)
  unfold Small.Binary.kept at h ⊢
  rw [b] at h ⊢
  refine ⟨x.result, ?_⟩
  rw [← settle_up f.pair.fits h (stores r ▸ y)]
  exact congrArg _ x.result
theorem inPlace (h : Small.InPlace (binary T B) code bare F) : Processor.InPlace B code bare (shows V (op T B.I.bytes.toArray) F) := by
  obtain ⟨G, h⟩ := h
  refine ⟨hashes V (op T B.I.bytes.toArray) B.I.hooks G, fun e P ins j σ O r z => ?_⟩
  obtain ⟨n, s, g, a⟩ := start f r
  have h := fun J O => h e (place V P) ins J s O ((a true).2.2 J) z
  have one : ∀ O, Ev.fault ∉ trace O (code e) ins → B.kept code e P ins j true O σ =
      ((F e (place V P) (ins.map (·.length))).feed (trace O (code e) ins)).1.map (up (lifted V (op T B.I.bytes.toArray) P.code)) := fun O hn => by
    obtain ⟨J, b⟩ := events f r g (a true).1 (a true).2.1 O
    obtain ⟨x, y⟩ := (h J O).1 hn
    rw [(b (calm_of x hn)).2, y]; rfl
  refine ⟨fun hn => ⟨?_, (one O hn).trans (feed_after ..).symm⟩, fun hn => ?_⟩
  · obtain ⟨x, y⟩ := (h id O).1 hn
    exact (congrArg noLeak (one O hn)).trans ((noLeak_up ..).trans (y ▸ x))
  · obtain ⟨J, b⟩ := events f (i := false) { r with } g (a false).1 (a false).2.1 O
    obtain ⟨x, y⟩ := (h J keccakOracle).1 hn
    obtain ⟨p, q⟩ := (h J O).2 hn
    have k := (b (calm_of (p ▸ (marks_replace ..).trans x) hn)).2
    refine ⟨?_, ?_⟩
    · have nf := calm_of x hn
      obtain ⟨u, w, c1, c2⟩ := events_calm f (calm_settle _ _ nf)
      have c3 : (binary T B).kept code e (place V P) ins J true keccakOracle s = settle _ (u ++ [.leak w]) := congrArg _ c2
      obtain ⟨l, -, v, rfl⟩ := settled _ u w (c3 ▸ nf)
      rw [settle_ends _ _ l] at c3
      rw [k, p, one _ hn]
      refine Eq.trans ?_ (congrArg (fun x => replace _ (List.map _ x)) (c3.symm.trans y))
      rw [c3]
      exact (replace_up G v (fun _ => rfl) f.hooks c1).1
    · rw [k, List.getLast?_map, q]
      refine congrArg (fun x => some (Ev.leak x)) (swept (c := B.call code e P ins j true) (J := J) f.pair.fits f.target f.stack ?_)
      have a := r.ranges.2.2 _ List.mem_cons_self
      have := r.stack.1
      simp only [Processor.Call.rights] at a; omega
omit f in
theorem caller (p : Pair T V) (t : B.T = V.T) (he : ∀ e, (B.entry e).1 < 2 ^ 33) (h : ∃ H : Small.Caller ε, H.Ok (binary T B) code) :
    ∃ H : Processor.Caller ε, H.Ok B code := by
  obtain ⟨H, h⟩ := h
  obtain ⟨U, I, en⟩ := B
  cases t
  exact ⟨⟨fun e l => let P := H.place e l; ⟨P.code, P.io, P.work, P.arr, P.caller, P.back, locs P.regs⟩, fun e ins => conc (H.start e ins), fun _ _ => id⟩,
    fun e ins a b => ready_up p rfl (he e) (h e ins a b) ..⟩

end Small.Bridge.Lift
