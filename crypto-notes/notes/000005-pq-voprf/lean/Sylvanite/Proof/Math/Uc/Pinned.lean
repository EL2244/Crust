import Sylvanite.Spec.Uc.Frugal
import Sylvanite.Spec.Uc.Sealed
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Proof.Math.Hash
import Sylvanite.Proof.Math.Pack
import Sylvanite.Proof.Math.Uc.Fixed
import Sylvanite.Proof.Math.Uc.RefuseBase
import Sylvanite.Proof.Math.Uc.TieFamily
/-! Servers release the same public key again. -/
open ENNReal
namespace Sylvanite.Final.Uc
open Model
open Sylvanite.Comp hiding pure
variable {Q Leak Leak' α : Type} {R : Q → Type} {M : Model Q R} {free : Q → Prop} {S : Scheme Q R Leak}

variable (S) in
def Republishes : Prop := ∃ g : S.SK → Bytes,
  (∀ s, Leaves (fun o => ∀ k ∈ o.2, k.2 = g k.1) (S.keyGen s)) ∧
    ∀ sk, Leaves (fun o => ∀ pk ∈ o.2, pk = g sk) (S.upkeep sk)

theorem Republishes.lower {Q' R'} (h : Republishes S) (ι : ∀ q, Comp Q' R' (R q)) :
    Republishes (S.lower ι) :=
  let ⟨g, a, b⟩ := h; ⟨g, fun s => (a s).of_subst ι, fun k => (b k).of_subst ι⟩

theorem Republishes.mapLeak (h : Republishes S) (f : Leak → Leak') : Republishes (S.mapLeak f) :=
  let ⟨g, a, b⟩ := h; ⟨g, fun s => (a s).map' fun _ e => e, fun k => (b k).map' fun _ e => e⟩

theorem republishes_typed {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
    (Y : Parties C N Leak) (Good) : Republishes (typed W Y Good) := by
  refine ⟨fun k => W.pk (k.1.pk, k.1.π), fun s => ?_, fun k => .map _ fun _ _ e => (Option.some.inj e).symm⟩
  dsimp only [typed]; split
  · exact .pure nofun
  refine Leaves.of_subst (.bind _ fun ⟨l, k⟩ => ?_) _
  dsimp only; split
  · exact .bind _ fun _ => .pure (by rintro _ ⟨⟩; rfl)
  · exact .pure nofun

theorem leaves_parties {g : S.SK → Bytes} (a : ∀ s, Leaves (fun o => ∀ k ∈ o.2, k.2 = g k.1) (S.keyGen s))
    (b : ∀ sk, Leaves (fun o => ∀ pk ∈ o.2, pk = g sk) (S.upkeep sk)) (lim) (q : Call free) (s)
    (hs : ∀ k, some k ∈ s.1.keys → k.2 = g k.1) :
    Leaves (fun o => (∀ k, some k ∈ o.2.1.keys → k.2 = g k.1) ∧ match q, o with
      | .key _, o => o.2.1.keys.map (·.map Prod.snd) =
          s.1.keys.map (·.map Prod.snd) ++ [o.1.2.map Prod.fst]
      | .upkeep i, o => o.2.1.keys = s.1.keys ∧
          ∀ pk ∈ o.1.2, (s.1.keys.map (·.map Prod.snd))[i]?.join = some pk
      | _, o => o.2.1.keys = s.1.keys) (parties S lim q s) := by
  have on : ∀ {β} (i) (d : β) c, Leaves (fun o => o.2 = s.1) (S.onKey s.1 i d c) := fun i d c => by
    unfold Scheme.onKey; split
    exacts [.map _ fun _ => rfl, .pure rfl]
  cases q with
  | hash | cli => exact .map _ fun _ => ⟨hs, rfl⟩
  | corrupt | eval | value | check =>
    refine Leaves.map' (q := fun o => o.2 = s.1) (by unfold Scheme.servers; exact on ..) fun _ e => ?_
    exact ⟨e ▸ hs, congrArg (·.keys) e⟩
  | upkeep i =>
    refine Leaves.map' (q := fun o => o.2 = s.1 ∧ ∀ pk ∈ o.1.2,
      (s.1.keys.map (·.map Prod.snd))[i]?.join = some pk) ?_ fun _ e => ⟨e.1 ▸ hs, e.1 ▸ rfl, e.2⟩
    simp only [Scheme.servers, Scheme.onKey]; split
    · rename_i k e
      refine ((b k.1).map' (q := _) (p := fun o => ∀ pk ∈ o.2, pk = g k.1) fun _ x => x).map'
        fun o x => ⟨rfl, fun pk m => ?_⟩
      simp [e, x pk m, hs k (List.mem_of_getElem? e)]
    · exact .pure ⟨rfl, nofun⟩
  | key src =>
    refine Leaves.map' (q := fun o => ∃ k, (∀ x ∈ k, x.2 = g x.1) ∧ o.2.keys = s.1.keys ++ [k] ∧
      o.1.2.map Prod.fst = k.map Prod.snd) ?_ ?_
    · have n : Leaves (fun o => o.2.keys = s.1.keys) (S.newSeed src s.1) := by
        rcases src with _ | ⟨j, l⟩ <;> simp only [Scheme.newSeed]
        · exact .map _ fun _ => rfl
        · split_ifs
          exacts [.pure rfl, .bind _ fun _ => .bind _ fun _ => .pure rfl]
      refine n.then' fun ⟨o, t⟩ e => ?_
      dsimp only at e ⊢; split
      · exact (a _).then' fun ⟨l, k⟩ x => .pure ⟨k, x, e ▸ rfl, by cases k <;> rfl⟩
      · exact .pure ⟨none, nofun, e ▸ rfl, rfl⟩
    · rintro o ⟨k, x, e, e'⟩
      refine ⟨fun y m => ?_, by simp [e, e']⟩
      rw [e, List.mem_append, List.mem_singleton] at m
      exact m.elim (hs y) fun m => x y m.symm

theorem real_pinned (h : Republishes S) (lim) (Z : Env M free Leak α) :
    real S lim (pinned Z) = real S lim Z := by
  obtain ⟨g, a, b⟩ := h
  rw [real, real, pinned, serve_map, serve_wrap, serve_eq_drive]
  simp only [Functor.map_map, run_map']
  refine Lift.eq_of ((run_lift_of fun t => (drive_lift (fun (x : _ × S.Servers × S.Clients) y =>
    x.2 = y ∧ x.1 = y.1.keys.map (·.map Prod.snd) ∧ ∀ k, some k ∈ y.1.keys → k.2 = g k.1) ?_ Z
    (s := ([], {}, {})) (s' := ({}, {})) ⟨rfl, rfl, nofun⟩ t).mono (fun _ _ x => x.1) le_rfl)) fun _ _ x => x
  rintro q ⟨_, s⟩ _ t ⟨rfl, e, hs⟩
  dsimp only at e hs ⊢
  subst e
  have l := ((leaves_parties a b lim q s hs).of_subst
    (fun q => ask (Q := M.E ⊕ Q) (R := SumR M.RE R) (.inr q))).run M.step t
  rw [through_serve]
  cases q <;> simp only [pin, serve_map, serve_call, Functor.map_map, run_map] <;>
    refine Lift.map_left ?_
  all_goals refine Lift.refl _ fun o m => ?_
  case key => exact ⟨rfl, ⟨rfl, (l o m).2.symm, (l o m).1⟩, rfl⟩
  case upkeep =>
    refine ⟨Prod.ext rfl ?_, ⟨rfl, congrArg _ (l o m).2.1.symm, (l o m).1⟩, rfl⟩
    have := (l o m).2.2
    rcases o with ⟨⟨⟨_, _ | pk⟩, _⟩, _⟩
    exacts [rfl, if_pos (decide_eq_true (this pk rfl))]
  all_goals exact ⟨rfl, ⟨rfl, congrArg _ (l o m).2.symm, (l o m).1⟩, rfl⟩

theorem keepsKey (h : Republishes S) :
    KeepsKey (M := M) fun lim E => real S lim E true := fun _ lim Z =>
  congrArg (· true) (real_pinned h lim Z)

theorem calls_pinned {w : Call free → ℕ} {n} {Z : Env M free Leak α} (h : Calls Z w n) :
    Calls (pinned Z) w n :=
  (h.wrap (fun q _ => by cases q <;> exact (Calls.call w _).map _) _).map _

theorem hashes_pinned {n} {Z : Env M free Leak α} (h : Model.Hashes Z n) : Model.Hashes (pinned Z) n :=
  (Model.Hashes.wrap (w := fun _ => 0) (fun q _ => by cases q <;> exact (Model.Hashes.call _).map _) h
    (Calls.zero Z) _).map _

theorem wrap_pinned {σ} {k : ∀ q : Call free, σ → Env M free Leak (q.Ans R Leak × σ)}
    (h : ∀ q c l, (fun o => (o.1.1, o.1.2, o.2)) <$> wrap k (pin q l) c =
      (fun o => (o.1.1, o.2, o.1.2)) <$> wrap pin (k q c) l) (E : Env M free Leak α) (c) :
    Prod.fst <$> wrap k (pinned E) c = pinned (Prod.fst <$> wrap k E c) := by
  simp only [pinned, wrap_map, wrap_wrap, Functor.map_map]
  rw [show (([], c) : List (Option Bytes) × σ) = Prod.swap (c, []) from rfl, wrap_map_state
    (k := fun q s => (fun o => (o.1.1, o.1.2, o.2)) <$> wrap pin (k q s.1) s.2) Prod.swap
    (fun q s => (h q s.1 s.2).trans (by rw [Functor.map_map]; rfl)), Functor.map_map]
  rfl

theorem sealed_pinned (m) (E : Env M free Leak α) : sealed m (pinned E) = pinned (sealed m E) := by
  refine wrap_pinned ?_ E _
  rintro (_ | _ | _ | _ | _ | _ | _ | (_ | _ | _)) c l <;>
    simp only [pin, Wire.step, wrap_map, wrap_call] <;> (try split_ifs) <;> rfl

section
variable {Z : Suite} [Nonempty (Fin Z.P.m)] {S : Scheme Bytes (Bridge.RB Bytes Block) Leak}
  {real : ∀ {free : Bytes → Prop}, ℕ∞ → Env Final.Rom free Leak Bool → ℝ≥0∞} {free : Bytes → Prop}
  {X : Simulator Final.Rom World.strings Leak} {D : Z.Setup} {red k} {E : Env Final.Rom free Leak Bool}
  {n : Count} {g T : ℕ}

theorem within_pinned (w : Within E Call.srvCalls Call.cliCalls n) :
    Within (pinned E) Call.srvCalls Call.cliCalls n :=
  ⟨hashes_pinned w.hash, calls_pinned w.key, calls_pinned w.upkeep, calls_pinned w.eval,
    calls_pinned w.value, calls_pinned w.check, calls_pinned w.session, calls_pinned w.close,
    calls_pinned w.load, calls_pinned w.start, calls_pinned w.finish⟩

end

end Sylvanite.Final.Uc
