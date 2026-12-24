import Pins.Broken
import Pins.Game
/-! The game against a signer whose key has a forgery under every oracle. -/
namespace MlDsa.Pins
open Skel Skel.Dist Signer Classical Orc
attribute [local irreducible] Fips.verify MlDsa.hash

theorem nat_inj {a b : Octets} (h : a.nat = b.nat) : a = b := (List.map_inj_right fun _ _ => Fin.ext).1 h
theorem via_lift {α : Type} (run : Unit → Exec) (w : World) (U : Orc α) :
    ((lift U).mapQ (·, ())).via (fun w c => step (run c.2) w c.1) w = U.map (·, w) := by
  induction U with
  | ret a => rfl
  | ask p k ih => rw [lift, Prog.mapQ, Prog.via]; exact congrArg (Prog.ask p) (funext ih)
  | coin d k ih => exact congrArg (Prog.coin d) (funext ih)
theorem via_map {Q A Q' A' α β τ : Type} (f : τ → Q → Prog Q' A' (A × τ)) (T : Prog Q A α) (h : α → β) (t) :
    (T.map h).via f t = (T.via f t).map fun r => (h r.1, r.2) := by
  induction T generalizing t with
  | ret => rfl
  | ask q k ih => simp only [Prog.map, Prog.bind, Prog.via, bind_assoc'] at ih ⊢; exact congrArg _ (funext fun r => ih ..)
  | coin d k ih => exact congrArg (Prog.coin d) (funext fun b => ih b t)
variable {pk : Bytes} {forge : Orc Octets} {M : Octets} (O : XQ → Problems.Y) (s : Bool) (g n : Nat)
  (hv : ∀ M σ, pk ≠ [] ∧ Gives O (Fips.verify [] M σ) (some false) ∧ Gives O (Fips.verify pk M []) (some false))
  (hf : ∃ σ v, Gives O forge σ ∧ Gives O (Fips.verify pk M.nat σ.nat) v ∧ v ≠ some false)
include hv hf
theorem rest (l : List Cmd) (hl : ∀ c ∈ l, c ≠ .make ∧ ∀ g q m r, c ≠ .sign g q true m r) (w : World) (f : w.fault = false)
    (k : w.keys = .replicate n (pk, [])) (lg : ∀ e ∈ w.log, e.2.1 = false ∧ e.2.2.2 = []) :
    (under O (((sends forge g M l).via (fun w c => step (broken pk c.2) w c.1) w).bind fun r => won s r.1 r.2)).E ind =
      ind (decide (g < n ∧ (g ∉ w.exposed ∧ .expose g ∉ l) ∧ (s ∨ (g, false, M.nat, []) ∉ w.log ∧ ∀ q r, .sign g q false M r ∉ l))) := by
  induction l generalizing w with
  | nil =>
    obtain ⟨σ, v, a, b, c⟩ := hf
    rw [sends, List.foldr_nil, via_map, via_lift, under_bind, under_map, under_map, gives_under a]
    by_cases e : g < n
    · have p : (w.keys.getD g ([], [])).1 = pk := by simp [k, e]
      have ne : σ.nat ≠ [] := fun z => c (b.unique (z ▸ (hv _ []).2.2))
      rw [gives_under (verdict O s g M σ w _ _ v (Lang.hash_gives ..) (Lang.hash_gives ..) (p ▸ b))]
      refine congrArg ind (decide_eq_decide.2 ⟨fun h => ?_, fun h => .inr ⟨c, h.2.1.1, fun x m => ?_⟩⟩)
      · obtain ⟨-, h1, h2⟩ := h.resolve_left (by simp [f])
        exact ⟨e, ⟨h1, nofun⟩, (Classical.em _).imp id fun z => ⟨fun m => z (h2 _ (.inl m)).1, nofun⟩⟩
      · have m := m.resolve_right fun m => nomatch (lg _ m).1
        obtain rfl : x = [] := (lg _ m).2
        exact ⟨h.2.2.resolve_right fun z => z.1 m, ne.symm⟩
    · have p : (w.keys.getD g ([], [])).1 = [] := by simp [k, e]
      rw [gives_under (verdict O s g M σ w _ _ _ (Lang.hash_gives ..) (Lang.hash_gives ..) (p ▸ (hv _ _).2.1))]
      simp [e, f]
  | cons c l ih =>
    replace ih := ih fun c m => hl c (List.mem_cons_of_mem _ m)
    have hc := hl c List.mem_cons_self
    rw [sends, List.foldr_cons, ← sends, Prog.via, bind_assoc', under_bind]
    cases c with
    | make => exact absurd rfl hc.1
    | xof p => rw [gives_under ((commands O _ w).1 p), ih w f k lg]; simp
    | expose g' =>
      rw [step, under_ret, ih _ (by exact f) (by exact k) (by exact lg)]
      refine congrArg ind (decide_eq_decide.2 (and_congr_right fun _ => and_congr ?_ (by simp)))
      simp only [List.mem_cons, Cmd.expose.injEq]; grind
    | again g' =>
      rw [step]
      split
      · rw [broken, under_map, under_ret, ih _ (by simp [f, Ev.isFault]) (by exact k) (by exact lg)]; simp
      · rw [under_ret, ih w f k lg]; simp
    | sign g' q x m r =>
      obtain rfl : x = false := by cases x; rfl; exact absurd rfl (hc.2 _ _ _ _)
      by_cases e : g' < n
      · rw [gives_under ((commands O (broken pk ()) w).2.2.1 g' q false m r pk [] [.reply [] []] (by simp [k, e]) (hv [] []).1 rfl),
          ih _ (by simp [f]) (by exact k) (by exact fun e i => (List.mem_cons.1 i).elim (fun z => z ▸ ⟨rfl, rfl⟩) (lg e))]
        refine congrArg ind (decide_eq_decide.2 (and_congr_right fun _ => and_congr (by simp) (or_congr_right ?_)))
        simp only [List.mem_cons, Cmd.sign.injEq, Prod.mk.injEq, reply, not_or]
        exact ⟨fun h => ⟨h.1.2, fun q' r' => ⟨fun z => h.1.1 ⟨z.1, trivial, by rw [z.2.2.2.1], rfl⟩, h.2 q' r'⟩⟩,
          fun h => ⟨⟨fun z => (h.2 q r).1 ⟨z.1, rfl, trivial, nat_inj z.2.2.1, rfl⟩, h.1⟩, fun q' r' => (h.2 q' r').2⟩⟩
      · rw [step, show w.keys[g']? = none by simp [k, e], under_ret, ih w f k lg]
        refine congrArg ind (decide_eq_decide.2 (and_congr_right fun t => and_congr (by simp) (or_congr_right ?_)))
        have : g ≠ g' := by omega
        simp [this]
omit hv hf in
theorem makes (T : Prog (Cmd × Unit) Ans Forgery) (v : Rat) (j : Nat) (w : World) (h : ∀ w' : World, w'.keys = w.keys ++ .replicate j (pk, []) →
    w'.log = w.log → w'.exposed = w.exposed → w'.fault = w.fault →
    (under O ((T.via (fun w c => step (broken pk c.2) w c.1) w').bind fun r => won s r.1 r.2)).E ind = v) :
    (under O ((((List.replicate j Cmd.make).foldr (fun c k => .ask (c, ()) fun _ => k) T).via (fun w c => step (broken pk c.2) w c.1) w).bind
      fun r => won s r.1 r.2)).E ind = v := by
  induction j generalizing w with
  | zero => exact h w (by simp) rfl rfl rfl
  | succ j ih =>
    rw [List.replicate_succ, List.foldr_cons, Prog.via, bind_assoc', step, Prog.bind, under_coin,
      E_congr _ (g := fun _ => v) fun ξ => ?_, E_const,
      show (Problems.unifT Seed).mass = 1 from mass_unif Problems.PF.univ_ne, Rat.one_mul]
    exact ih _ fun w' a b c d => h w' (by rw [a, List.replicate_succ]; simp [reply]) b c (by simpa [Ev.isFault] using d)
omit O hv hf in
theorem weak (hv : ∀ O M σ, pk ≠ [] ∧ Gives O (Fips.verify [] M σ) (some false) ∧ Gives O (Fips.verify pk M []) (some false))
    (hf : ∀ O, ∃ σ v, Gives O forge σ ∧ Gives O (Fips.verify pk M.nat σ.nat) v ∧ v ≠ some false)
    (l : List Cmd) (hl : ∀ c ∈ l, c ≠ .make ∧ ∀ g q m r, c ≠ .sign g q true m r) :
    succ (broken pk) s (sends forge g M (.replicate n .make ++ l)) =
      if g < n ∧ .expose g ∉ l ∧ (s ∨ ∀ q r, .sign g q false M r ∉ l) then 1 else 0 := by
  generalize e : decide (g < n ∧ .expose g ∉ l ∧ (s ∨ ∀ q r, .sign g q false M r ∉ l)) = b
  refine (lazy_eq_of_under Problems.PF.univ_ne _ (.ret b) [] ind ind fun O _ => ?_).trans ?_
  · rw [sends, List.foldr_append, ← sends, under_ret]
    refine makes O s _ _ n {} fun w a b c d => ?_
    rw [rest O s g n (hv O) (hf O) l hl w d a (by rw [b]; nofun), b, c, ← e]; simp
  · rw [← e]; simp [Prog.run, ind]
end MlDsa.Pins
