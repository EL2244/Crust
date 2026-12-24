import Gyre.Engine.Witness.Winnable
import Gyre.Band.Engine.Strong.Witness.Wins
/-! # Control: a forger that may search for a signature wins the games with wide masks

A run that starts no signing task is the same under every circuit. So the forger of Gyre.Engine.Witness.winnable wins here too. -/
noncomputable section
namespace Gyre.Engine.BandWins
open Common Gyre.Engine.Witness Gyre.Engine.Progress Classical Finset
open Gyre.Band.Engine (band good)
variable {p : Setup} {α : Type} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p}

/-- All processes serve key generation. -/
def KeyOnly (s : State p) : Prop := ∀ x ∈ s.procs, x.task = .keygen
/-- The moves that start a process for signing. -/
def signing : Move p → Bool | .start _ (.sign ..) => true | _ => false
abbrev plain : Hook p Empty (fun _ => Unit) Unit := fun _ _ _ _ _ v z => pure (v, z)
theorem leaves_map {Z α β : Type} {V : Z → Type} {P : β → Prop} (c : Prog Z V α) {f : α → β} (h : ∀ a, P (f a)) :
    Leaves P (f <$> c) := leaves_bind_all c h
theorem step_keeps (Γ : Suite) (n) (x : Proc p) (sid : Sid p) (mv : Move p) (s : State p) (same : KeyOnly s) (hx : x.task = .keygen) :
    Leaves (fun y => KeyOnly y.2.1) (step Γ H E plain ω n x sid mv s ()) := by
  have set : ∀ (x' : Proc p) (s' : State p), s'.procs = s.procs.set n x' → x'.task = x.task → KeyOnly s' := fun x' s' a b y hy => by
    rw [a] at hy
    exact (List.mem_or_eq_of_mem_set hy).elim (same y) fun e => e ▸ b.trans hx
  unfold step
  dsimp only
  generalize node Γ H E ω s sid x.party x.view = c
  obtain ⟨c, locked⟩ := c
  split
  · show KeyOnly _
    split
    · exact same
    · exact set _ _ rfl rfl
  · show KeyOnly (Prod.fst (Prod.snd (ite _ _ _)))
    split <;> exact same
  · split
    · exact same
    · refine leaves_bind_all _ fun γ => ?_
      show KeyOnly (ite _ _ _)
      split <;> exact set _ _ rfl rfl
  split
  · exact same
  split
  · split
    · exact leaves_map _ fun _ => same
    · exact same
  · show KeyOnly (ite _ _ _)
    split
    · exact set _ _ rfl rfl
    · exact same
  · exact leaves_map _ fun _ => set _ _ rfl rfl
  · exact same
  · show KeyOnly (ite _ _ _)
    split
    · exact set _ _ rfl rfl
    · exact same
  · exact set _ _ rfl rfl
  · cases locked <;> exact same
  · cases locked <;> exact set _ _ rfl rfl
  · show KeyOnly (ite _ _ _)
    split
    · split <;> exact set _ _ rfl rfl
    · exact same
  · exact same
theorem step_eq (Γ Γ' : Suite) (n) (x : Proc p) (M : Members p) (mv : Move p) (s : State p) :
    step Γ H E plain ω n x (.keygen, M) mv s () = step Γ' H E plain ω n x (.keygen, M) mv s () := by
  have : node Γ H E ω s (.keygen, M) x.party x.view = node Γ' H E ω s (.keygen, M) x.party x.view := by
    unfold node; split <;> rfl
  unfold step
  dsimp only
  rw [this]
theorem answer_keeps (Γ Γ' : Suite) (mv : Move p) (s : State p) (same : KeyOnly s) (hm : signing mv = false) :
    answer Γ H E plain ω mv (s, ()) = answer Γ' H E plain ω mv (s, ()) ∧
    Leaves (fun y => KeyOnly y.2.1) (answer Γ H E plain ω mv (s, ())) := by
  have key : ∀ o : Option (Proc p), s.procs[mv.proc]? = o →
      ((match o with
        | none => pure ([], s, ())
        | some x => x.members.elim (pure ([], s, ())) fun M => step Γ H E plain ω mv.proc x (x.task, M) mv s () :
        Act p Empty (fun _ => Unit) (List Fq × State p × Unit)) = match o with
        | none => pure ([], s, ())
        | some x => x.members.elim (pure ([], s, ())) fun M => step Γ' H E plain ω mv.proc x (x.task, M) mv s ()) ∧
      Leaves (fun y => KeyOnly y.2.1) (match o with
        | none => pure ([], s, ())
        | some x => x.members.elim (pure ([], s, ())) fun M => step Γ H E plain ω mv.proc x (x.task, M) mv s () :
        Act p Empty (fun _ => Unit) (List Fq × State p × Unit)) := by
    rintro (_ | x) hx
    · exact ⟨rfl, same⟩
    · have t := same x (List.mem_of_getElem? hx)
      dsimp only
      cases x.members
      · exact ⟨rfl, same⟩
      · exact ⟨by rw [Option.elim_some, Option.elim_some, t]; exact step_eq .., step_keeps Γ _ x _ mv s same t⟩
  cases mv
  case hash => exact ⟨rfl, leaves_map _ fun _ => same⟩
  case pad =>
    refine ⟨rfl, ?_⟩
    simp only [answer]
    split
    · exact leaves_map _ fun _ => same
    · exact same
  case start i t =>
    refine ⟨rfl, ?_⟩
    have e : t = .keygen := by cases t; exacts [rfl, by cases hm]
    show KeyOnly (ite _ _ _)
    refine iteInduction (motive := KeyOnly) (fun _ y hy => ?_) fun _ => same
    exact (List.mem_append.1 hy).elim (same y) fun h => by rw [List.mem_singleton.1 h]; exact e
  case deal n M =>
    refine ⟨by unfold answer; dsimp only; split <;> rfl, ?_⟩
    simp only [answer]
    rcases hx : s.procs[(Move.deal n M).proc]? with _ | x
    · exact same
    · dsimp only
      split
      · exact leaves_bind_all _ fun γ y hy => (List.mem_or_eq_of_mem_set hy).elim (same y) fun e =>
          e ▸ same x (List.mem_of_getElem? hx)
      · exact same
  all_goals
    have := key _ rfl
    unfold answer
    dsimp only
    generalize s.procs[Move.proc _]? = o at this ⊢
    cases o <;> exact this
theorem bind_congr_leaves {Z β γ : Type} {V : Z → Type} {P : β → Prop} {c : Prog Z V β} (hc : Leaves P c) {f g : β → Prog Z V γ}
    (h : ∀ b, P b → f b = g b) : c >>= f = c >>= g := by
  induction c with
  | ret a => exact h a hc
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (hc r))
/-- A program that starts no signing process gets the same answers under every circuit. -/
theorem serve_eq (Γ Γ' : Suite) (c : Lead p α) (hc : c.Calls signing 0) (s : State p) (hs : KeyOnly s) :
    c.serve (answer Γ H E plain ω) (s, ()) = c.serve (answer Γ' H E plain ω) (s, ()) := by
  induction c generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (hc b) s hs)
  | ask x k ih =>
    have hm : signing x = false := by have := hc.1; revert this; cases signing x <;> simp
    obtain ⟨e, l⟩ := answer_keeps (H := H) (E := E) (ω := ω) Γ Γ' x s hs hm
    show answer Γ H E plain ω x (s, ()) >>= _ = answer Γ' H E plain ω x (s, ()) >>= _
    rw [← e]
    exact bind_congr_leaves l fun y hy => ih y.1 (by simpa using hc.2 y.1) y.2.1 hy
theorem game_eq (Γ Γ' : Suite) (NG N : ℕ) (𝒜 : Adversary p) (h : 𝒜.Calls signing 0) : game Γ H E NG N 𝒜 = game Γ' H E NG N 𝒜 := by
  have : play Γ H E (fun _ => plain) () 𝒜 = play Γ' H E (fun _ => plain) () 𝒜 :=
    congrArg (Prog.draw (unif (Coins p))) (funext fun ω => congrArg (aside Ask.law) (serve_eq Γ Γ' 𝒜 h _ fun _ h => by cases h))
  exact congrArg (· >>= _) this
theorem each_free {n : ℕ} {β : Type} {f : Fin n → Lead p β} (h : ∀ i, (f i).Calls signing 0) : (each n f).Calls signing 0 :=
  (Prog.Calls.each h).mono (by simp)
theorem bind_free {β : Type} {c : Lead p α} {f : α → Lead p β} (h : c.Calls signing 0) (hf : ∀ a, (f a).Calls signing 0) :
    (c >>= f).Calls signing 0 := h.bind_le hf le_rfl
theorem every_free (J : Finset (Party p)) (M) (mv : ℕ → Move p) (h : ∀ n, signing (mv n) = false) : (every J M mv).Calls signing 0 :=
  each_free fun _ => .ite (.call_zero (h _) _) trivial
theorem lead_free (sid D h m) (n : ℕ) (U : View p) : (lead H E sid D h m n U).Calls signing 0 := by
  induction n generalizing U with
  | zero => trivial
  | succ n ih =>
    unfold lead
    split
    · exact bind_free (every_free _ _ _ fun _ => rfl) fun _ => bind_free (every_free _ _ _ fun _ => rfl) fun _ => ih _
    · exact bind_free (.call_zero rfl _) fun _ => bind_free (every_free _ _ _ fun _ => rfl) fun _ => ih _
    · exact bind_free (every_free _ _ _ fun _ => rfl) fun _ => bind_free (every_free _ _ _ fun _ => rfl) fun _ => ih _
    · exact bind_free (every_free _ _ _ fun _ => rfl) fun _ => bind_free (every_free _ _ _ fun _ => rfl) fun _ => ih _
    · exact bind_free (every_free _ _ _ fun _ => rfl) fun _ => ih _
    · exact bind_free (every_free _ _ _ fun _ => rfl) fun _ => trivial
    · trivial
theorem searcher_free (J : Finset (Party p)) (m : Bytes) : (searcher H E J m).Calls signing 0 :=
  .map <| bind_free (each_free fun _ => .ite (.call_zero rfl _) trivial) fun _ => bind_free (every_free _ _ _ fun _ => rfl) fun _ =>
    bind_free (each_free fun _ => .call_zero rfl _) fun _ => bind_free (every_free _ _ _ fun _ => rfl) fun _ => .map (lead_free ..)
/-- Each win of the ordinary game is a win of the strong game. -/
theorem strong_wider (hp : p.Ok) (NG N : ℕ) (𝒜 : Adversary p) :
    (World.plain H E).Pr (game band H E NG N 𝒜) ≤ (World.plain H E).Pr (BandStrong.game H E NG N 𝒜) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  refine (game_mean NG N 𝒜).trans_le (le_of_le_of_eq ?_ (BandStrong.game_mean' NG N 𝒜).symm)
  refine mean_mono _ fun ω _ => mean_mono _ fun y hy => ind_mono fun h => ?_
  exact ⟨h.1, h.2.1, fun g => h.2.2.1 (BandStrong.Witness.given_excused hp (real_reached 𝒜 ω y hy) g), h.2.2.2⟩
/-- With no bound on its work, a forger wins the ordinary and the strong game with a positive chance. -/
theorem winnable (H E) (hp : Roomy p) (hu : ∀ n, p.used (some 0) n = p.used none n) : ∃ m NG,
    0 < (World.plain H E).Pr (game band H E NG 0 (searcher H E (honest p) m)) ∧
    0 < (World.plain H E).Pr (BandStrong.game H E NG 0 (searcher H E (honest p) m)) := by
  obtain ⟨m, NG, h⟩ := Witness.winnable H E hp hu
  rw [game_eq gyre band NG 0 _ (searcher_free _ m)] at h
  exact ⟨m, NG, h, h.trans_le (strong_wider hp.ok ..)⟩
end Gyre.Engine.BandWins
