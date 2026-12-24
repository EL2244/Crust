import Small.LiftRun
import Small.KeepOn
import Sponge.Run
import SpongeEnd.Keep
/-! Runs over a permutation: those of the small machine are runs on the model. -/
namespace Small.Bridge.Lift
open Threshold Threshold.Processor Lang Sim Isa Classical
attribute [local irreducible] fuel

variable {T : Small.Target} {V : View} {c : Processor.Call} {n : Nat} {J : Small.State → Small.State} {s t : Small.State} {σ : Core.State}
theorem permute (S : Set T V c n) (I : Inv V c n s σ) {g} (hJ : J s = abs V n (c.junk σ) 0 g) {π l}
    (e : (down T V c J).permute π s = some (l, t)) :
    ∃ τ, c.permute π σ = some (l.map (map T V c), τ) ∧ Inv V c n t τ ∧ t.ghost = g := by
  have f := S.fits
  unfold Small.Call.permute at e
  simp only [rights_eq f S.target, down_eq, S.fp I.rel] at e
  obtain ⟨_, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨u, e3, e⟩ := Option.bind_eq_some_iff.1 e
  cases e
  have e2 := guard_some e1
  obtain ⟨⟨τ, r3, i, gh⟩, le⟩ := inner S I hJ e3 e2.1
  have a8 := load_eq I.rel (a := val σ c.T.fp + 8) (n := 8) (by omega)
  simp only [a8] at e1 e2 ⊢
  have le' := Sim.inside_le S.within.1 (fun r m => by simp [m]) e2.2
  have y : (fun j : Fin 200 => Fin.ofNat 256 (rd s.mem (Machine.load σ.mem (val σ c.T.fp + 8) 8 + j))) =
      fun j : Fin 200 => Fin.ofNat 256 (Machine.load σ.mem (Machine.load σ.mem (val σ c.T.fp + 8) 8 + j) 1) := funext fun j => by
    rw [← load_eq I.rel (n := 1) (by have := j.isLt; rw [I.size]; omega), load_one]; exact Fin.ext (Nat.mod_mod ..).symm
  have i' : Inv V c n (u.set 0 0) { τ with reg := fun l => if l = c.T.res then 0 else τ.reg l } := S.result i (x := 0) rfl u.done
  refine ⟨_, ?_, List.toArray_ofFn ▸ spliced S i' e2.2 (y := List.ofFn _) (Nat.le_of_eq List.length_ofFn), gh⟩
  unfold Processor.Call.permute
  simp only [e1, r3, Option.bind_eq_bind, Option.bind_some]
  rw [y, List.map_cons, List.map_cons, map, up, up, lifted_same (l := _ :: _) (by simp), load_eq I.rel (by omega), S.sp I.rel, I.ip, i.ip]
  rfl

def Placed (c : Processor.Call) (k : Nat) (σ : Core.State) : Prop := ((c.P.caller.drop 1).idxOf? σ.rip.toNat).isSome ∨ σ.rip.toNat = c.P.code + k
theorem runsOn (S : Set T V c n) {k π u w} {d} (hd : d = down T V c (junk V c n (Placed c k) (c.moveOn k π))) (h : Calm d (d.nextOn k π) s u w) :
    ∀ σ, Inv V c n s σ → Reach (plain c (Placed c k)) s.ghost σ →
      c.Ends (c.moveOn k π) σ ((u ++ [Ev.leak w]).map (map T V c)) ∧ 68 + (c.rights.write.tail.map (·.2)).sum ≤ w.length := by
  subst hd
  refine ends S (fun s σ ip w => ?_) (fun s σ I w g j l t e => ?_) h
  rotate_left; have ip := I.ip; rotate_left
  all_goals
    unfold Small.Call.nextOn Processor.Call.moveOn at *
    simp only [Placed, down_eq, ip] at *
    generalize (c.P.caller.drop 1).idxOf? σ.rip.toNat = p at *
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
theorem lifted_ne (hV : V.T.seen ≠ []) (ops code x y) : lifted V ops code (x :: y) ≠ [] := by
  rw [lifted.eq_def]
  (repeat' split) <;> simp_all [Sim.seen, Mop.shows]
theorem fill_one {G x} {r : Events} (h : x ≠ .leak []) : fill G (x :: r) = x :: fill G r := by
  rw [fill]; intro l t e _; exact h e
theorem fill_up (hV : V.T.seen ≠ []) {d : Small.Call} {k π u w ops} (G) (hd : ∀ j, d.durable j = true) (h : Calm d (d.nextOn k π) s u w) :
    (fill G (u ++ [.leak w])).map (up (lifted V ops d.P.code)) = fill (permutes V ops k G) ((u ++ [Ev.leak w]).map (up (lifted V ops d.P.code))) := by
  have ne : ∀ x y, up (lifted V ops d.P.code) (.leak (x :: y)) ≠ .leak [] := fun x y e => lifted_ne hV _ _ x y (Ev.leak.inj e)
  have single : ∀ G (x : Ev Store), fill G [x] = [x] := fun G x => by rw [fill, fill]; nofun
  induction h with
  | back => rw [List.nil_append, single, List.map_cons, List.map_nil, single]
  | @step s t l r w _ b _ ih =>
    rw [List.append_assoc]
    generalize r ++ [Ev.leak w] = r at ih ⊢
    unfold Small.Call.nextOn at b
    split at b
    · obtain ⟨x, y, z, rfl, q⟩ := out_shape hd b
      have o : z ≠ .leak [] ∧ up (lifted V ops d.P.code) z ≠ .leak [] := by cases z <;> first | (cases q; done) | exact ⟨nofun, nofun⟩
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
theorem calm_fill (G) (u : Events) (h : Ev.fault ∉ fill G u) : Ev.fault ∉ u := fun m => h <| by
  clear h
  fun_induction fill G u with
  | case1 _ _ ih => exact List.mem_append_right _ (ih (by simpa using m))
  | case2 _ _ _ ih => exact (List.mem_cons.1 m).elim (· ▸ List.mem_cons_self) fun m => List.mem_cons_of_mem _ (ih m)
  | case3 => exact m
theorem unhash_up (f) (u : Events) : unhash (u.map (up f)) = (unhash u).map (up f) := by
  unfold unhash
  rw [List.filter_map]
  exact congrArg (fun p => (u.filter p).map _) (funext fun x => by cases x <;> rfl)
theorem runOn_calm {d : Small.Call} {k π} (h : Ev.fault ∉ d.runOn k π fuel s) :
    ∃ u w, Calm d (d.nextOn k π) s u w ∧ d.runOn k π fuel s = u ++ [.leak w] := calm (R := d.runOn k π) (fun _ => rfl) runOn_succ fuel s h

variable {ε : Type} {B : Processor.Binary ε} {code : ε → Proc} {bare : ε → Prop} {F : ε → Small.Place → List Nat → Tr} {k : Nat} (f : Fine T V B)
include f
theorem inPlaceOn (h : Small.InPlaceOn k (binary T B) code bare F) : Processor.InPlaceOn k B code bare (shows V (op T B.I.bytes.toArray) F) := by
  intro π hπ e P ins j σ c t r z hn hf
  obtain ⟨n, s, g, a⟩ := start f r
  obtain ⟨S, I, a⟩ := a true
  obtain ⟨x, y⟩ := h π hπ e (place V P) ins (junk V c n (Placed c k) (c.moveOn k π)) s (a _) z hn hf
  have nf := calm_of x hn
  obtain ⟨u, w, b, d⟩ := runOn_calm (calm_settle _ _ nf)
  obtain ⟨p, q⟩ := runsOn S rfl b σ I (g ▸ .refl _)
  rw [d] at x y nf
  have m := (congrArg (settle _) p.result).trans (settle_up f.pair.fits nf (stores r ▸ q))
  exact ⟨(congrArg noLeak m).trans ((noLeak_up ..).trans x), m.trans (by rw [y, shows, feed_after, unhash_up]; rfl)⟩
theorem permutesIn (h : Small.InPlace (binary T B) code bare F) (g : Small.PermutesIn k (binary T B) code bare) : Processor.PermutesIn k B code bare := by
  obtain ⟨G, h⟩ := h
  obtain ⟨K, hK⟩ := g
  refine ⟨permutes V (op T B.I.bytes.toArray) k K, fun e P ins j σ O r z hn => ?_⟩
  obtain ⟨n, s, g, a⟩ := start f r
  have h := fun J O => h e (place V P) ins J s O ((a true).2.2 J) z
  have hK := fun J => hK e (place V P) ins J s O ((a false).2.2 J) z hn
  obtain ⟨S, I, -⟩ := a false
  have nf : ∀ J, Ev.fault ∉ (binary T B).kept code e (place V P) ins J false O s := fun J =>
    calm_of (((h J O).2 hn).1 ▸ (marks_replace ..).trans ((h J _).1 hn).1) hn
  have one : ∀ J, ∃ u v, ((binary T B).call code e (place V P) ins (fun _ => true) J false).events O s = u ++ [.leak (v ++
      (final (ins.getD 0 [], ins.getD 1 []) u).1 ++ (final (ins.getD 0 [], ins.getD 1 []) u).2)] ∧
      replace G ((F e (place V P) (ins.map (·.length))).feed (trace keccakOracle (code e) ins)).1 = u ++ [.leak v] := fun J => by
    obtain ⟨u, w, -, c2⟩ := events_calm f (calm_settle _ _ (nf J))
    have c3 : (binary T B).kept code e (place V P) ins J false O s = settle _ (u ++ [.leak w]) := congrArg _ c2
    obtain ⟨l, -, v, rfl⟩ := settled _ u w (c3 ▸ nf J)
    rw [settle_ends _ _ l, ((h J O).2 hn).1, ((h J _).1 hn).2] at c3
    exact ⟨u, v, c2, c3⟩
  obtain ⟨J, b⟩ := events f r g S I O
  let c := B.call code e P ins j false
  let J' := junk V c n (Placed c k) (c.moveOn k Sponge.keccakF)
  obtain ⟨u, v, x, y⟩ := one J
  obtain ⟨u', v', x', y'⟩ := one J'
  obtain ⟨rfl, q⟩ := List.append_inj' (y.symm.trans y') rfl
  cases q
  obtain ⟨u, w, p, q⟩ := runOn_calm (calm_fill K _ (hK J' ▸ calm_settle _ _ (nf J')))
  have hV : V.T.seen ≠ [] := by rcases f.pair with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> nofun
  rw [(b (nf J)).1, x, ← x', hK J', q]
  exact (fill_up hV K (fun _ => rfl) p).trans (congrArg _ (runsOn S rfl p σ I (g ▸ .refl _)).1.result.symm)

end Small.Bridge.Lift
