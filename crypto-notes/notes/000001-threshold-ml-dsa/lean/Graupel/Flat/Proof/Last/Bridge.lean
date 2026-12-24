import Graupel.Flat.Proof.Last.Defs
/-! # The last lock secret: a code in a world, as the steps on three acts -/
noncomputable section
namespace Graupel.Flat.Signer.Fifth
open Classical Finset Function Common Common.Hop
open Graupel.Proof.Sign (Caps Held Fine placed)
open Graupel.Lock (told coin joined)
open scoped ENNReal
variable {Q' Q'' σ ω α : Type} {R : Q' → Type} {R' : Q'' → Type} (C : Caps) (k : Holder)
section
variable (g : (x : Q') → Prog Q'' R' (R x)) (H : Bytes → Prog Q' R Out)
theorem via_picked (d : Try) (o : Fin 16 → Out) : (picked k H d o).via g = picked k (fun y => (H y).via g) d o := by
  simp only [picked, firstPick, Common.via_map, Common.via_bind, via_each, Common.via_pure]
theorem via_repicked (d : Try) : (repicked k H d).via g = repicked k (fun y => (H y).via g) d := by
  simp only [repicked, via_picked, Common.via_bind, via_each, Common.via_pure]
theorem via_forges (pub : PK) (l : List Bytes) (o : Output) :
    (forges pub H l o).via g = forges pub (fun y => (H y).via g) l o := by
  cases o <;> simp only [forges, Option.elim, Common.via_bind, via_verify', via_digest', Common.via_pure]
end
variable (up : (z : Inner) → Prog Q' R z.Ans) (ora : (z : Inner) → σ → Prog Q' R (z.Ans × σ))
  (lock : (x : Close) → Try → σ → Held → Prog Q' R (x.Symbols × σ))
theorem serve_quiet (more) (u : Use) (calm : ∀ x, u ≠ .close x) (t : Trials) (s : σ) :
    (shaped C k up ora more lock).serve C k.pk (.use u) (t, s) =
      (fun r => (r.1, r.2, s)) <$> (quiet C k u t).via fun y => up (.inl (.H y)) := by
  rcases u with x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x
  · cases hb : t.blocks[x.no]? <;> cases hs : t.stage x.τ <;> simp only [quiet, Code.serve, hb, hs] <;> try rfl
    split_ifs <;> rfl
  · cases hs : t.stage τ <;> simp only [quiet, Code.serve, hs] <;> try rfl
    simp only [shaped, real, Common.via_map, Common.via_bind, via_digest', via_each, via_picked, Common.via_call, _root_.map_bind,
      Functor.map_map]
  · cases hs : t.stage τ <;> simp only [quiet, Code.serve, hs] <;> try rfl
    split_ifs
    · simp only [shaped, real, telling, Common.via_map, via_ite, via_repicked, Common.via_call, Common.via_pure,
        Functor.map_map]
    · rfl
  · exact absurd rfl (calm x)
theorem serve_told (more) {x : Close} {t : Trials} {μ d} (hs : t.stage x.τ = .told μ d) (s : σ) :
    (shaped C k up ora more lock).serve C k.pk (.use (.close x)) (t, s) = (fun r => (some r.1, closed t x μ d, r.2)) <$>
      closing C x d (lock x d s) (unlockMasks C.bits k.zMatrix d.uk) s := by
  simp only [Code.serve, hs]; rfl
variable (G : Values) (world : (y : Q') → ω → PMF (R y × ω)) (note : σ → List Named → σ)
theorem with_hashes {H : Bytes → Prog Q' R Out} {w : ω} (still : ∀ y, lawWith world (H y) w = .pure (G (.inl (.H y)), w))
    (p : Prog Bytes (fun _ => Out) α) : lawWith world (p.via H) w = (told (hashes G) p).map (·, w) :=
  Lock.with_via world (g := fun y => G (.inl (.H y))) still p
/-- The world answers H and the lock's cells by the fixed values. -/
structure Still : Prop where
  hash : ∀ y w, lawWith world (up (.inl (.H y))) w = .pure (G (.inl (.H y)), w)
  oraH : ∀ y s w, lawWith world (ora (.inl (.H y)) s) w = .pure ((G (.inl (.H y)), s), w)
  oraCell : ∀ c s w, lawWith world (ora (.inr c) s) w = .pure ((G (.inr c), s), w)
variable {up ora G world}
theorem step_eq (h : Still up ora G world) (x : Call Inner (Fin 8)) (t : Trials) (s : σ) (w : ω) :
    lawWith world ((shaped C k up ora (noting C note) lock).serve C k.pk x (t, s)) w =
      (lawWith (acts world ora note lock) (outline C k G x t) (s, w)).map fun r => ((r.1.1, r.1.2, r.2.1), r.2.2) := by
  have calm (u : Use) (c : ∀ x, u ≠ .close x) :
      lawWith world ((shaped C k up ora (noting C note) lock).serve C k.pk (.use u) (t, s)) w =
        (lawWith (acts world ora note lock) (sample (told (hashes G) (quiet C k u t))) (s, w)).map
          fun r => ((r.1.1, r.1.2, r.2.1), r.2.2) := by
    rw [serve_quiet C k up ora lock _ u c, lawWith_map, with_hashes G world (h.hash · w), lawWith_sample]
    simp only [PMF.map_comp, comp_def]
  rcases x with (((y | ⟨id, p, r⟩) | c) | nb | (x | ⟨τ, msg, W⟩ | ⟨τ, r⟩ | x))
  · refine (lawWith_map ..).trans ((congrArg _ (h.oraH y s w)).trans ?_)
    simp only [outline, lawWith_pure, PMF.pure_map]
  · refine (lawWith_map ..).trans ?_
    simp only [outline, lawWith_map, lawWith_call, acts, PMF.map_comp, comp_def]
    rfl
  · refine (lawWith_map ..).trans ((congrArg _ (h.oraCell c s w)).trans ?_)
    simp only [outline, lawWith_pure, PMF.pure_map]
  · simp only [Code.serve, outline, shaped, real, noting, fresh]
    split_ifs
    · simp only [lawWith_map, lawWith_seq, lawWith_sample, lawWith_call, acts, PMF.map_comp, comp_def, PMF.map_bind,
        PMF.bind_map, PMF.pure_map, Option.map_some]
      rfl
    · simp only [lawWith_map, lawWith_pure, PMF.pure_map, Option.map_none]
  · exact calm _ nofun
  · exact calm _ nofun
  · exact calm _ nofun
  · cases hs : t.stage x.τ with
    | told μ d =>
      rw [serve_told C k up ora lock _ hs]
      simp only [outline, hs, closing]
      cases d.held with
      | none => simp only [Option.elim, lawWith_map, lawWith_pure, PMF.pure_map]
      | some a =>
        by_cases ag : x.agreed
        · simp only [Option.elim, if_pos ag, lawWith_map, lawWith_seq, lawWith_sample, lawWith_call, acts, PMF.map_comp,
            comp_def, PMF.map_bind, PMF.bind_map, cover]
        · simp only [Option.elim, if_neg ag, lawWith_map, lawWith_seq, lawWith_sample, lawWith_pure, PMF.map_comp, comp_def,
            PMF.pure_bind, cover]
    | _ => simp only [Code.serve, outline, hs, lawWith_pure, PMF.pure_map]
/-- A whole run in the world is a mean, over the holders, of runs on the acts. -/
theorem play_eq {ora : Holder → (z : Inner) → σ → Prog Q' R (z.Ans × σ)}
    (lock : Holder → (x : Close) → Try → σ → Held → Prog Q' R (x.Symbols × σ)) (h : ∀ k, Still up (ora k) G world)
    (start : PMF Holder) (s : σ) (w : ω) (B : Given → Prog (Call Inner (Fin 8)) InReply Output) :
    let code k := shaped C k up (ora k) (noting C note) (lock k)
    mean (lawWith world (play ((fun k => (k.toGiven, k, Tries.start, s)) <$> sample start) (hosting C code (·.pk))
      (fun o s => (code s.1).forges s.1.pk o s.2) B) w) (fun r => indB r.1) =
      mean start fun k => worth C k G (acts world (ora k) note (lock k)) (B k.toGiven) .start (s, w) := by
  intro code
  rw [play, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_lawWith_seq, mean_lawWith_serve]
  refine Lock.val_proj (h := under world (hosting C code (·.pk)))
    (fin := fun o u => mean (lawWith world ((code u.1.1).forges u.1.1.pk o u.1.2) u.2) fun r => indB r.1)
    (fun u : Trials × σ × ω => ((k, u.1, u.2.1), u.2.2)) (fun o u => ?_) (fun x u => ?_) (B k.toGiven) (.start, s, w)
  · have e : (code k).forges k.pk o (u.1, u.2.1) = (forges k.pk call u.1.freed o).via fun y => up (.inl (.H y)) := by
      rw [via_forges]; simp only [Common.via_call]; rfl
    show mean (lawWith world ((code k).forges k.pk o (u.1, u.2.1)) u.2.2) _ = _
    rw [e, with_hashes G world ((h k).hash · _), mean_map]
    exact avg_true _
  · obtain ⟨t, s, w⟩ := u
    simp only [Common.under, hosting, lawWith_map, code, step_eq C k (lock k) note (h k), PMF.map_comp, comp_def]
theorem worth_proj {σ' : Type} {a : Host σ} {a' : Host σ'} (π : σ' → σ)
    (e : ∀ x s, a x (π s) = (a' x s).map fun r => (r.1, π r.2)) (G : Values) (p) (t : Trials) (s : σ') :
    worth C k G a p t (π s) = worth C k G a' p t s := by
  have run {β : Type} (q : Prog Act Act.Reply β) (s : σ') :
      lawWith a q (π s) = (lawWith a' q s).map fun r => (r.1, π r.2) := by
    induction q generalizing s with
    | ret b => exact (PMF.pure_map (fun r : β × σ' => (r.1, π r.2)) (b, s)).symm
    | draw l f ih => exact (congrArg l.bind (funext fun b => ih b s)).trans (PMF.map_bind ..).symm
    | ask x f ih => simp only [lawWith, e, PMF.bind_map, PMF.map_bind, comp_def, ih]
  refine Lock.val_proj (h := under a (outline C k G)) (h' := under a' (outline C k G)) (fin := fun o u => verdict k G o u.1)
    (fin' := fun o u => verdict k G o u.1) (fun u : Trials × σ' => (u.1, π u.2)) (fun _ _ => rfl) (fun x u => ?_) p (t, s)
  simp only [Common.under, run, PMF.map_comp, comp_def]
end Graupel.Flat.Signer.Fifth
