import MoulinMajority.Proof.LinkFindPlan
open Common.Hop
noncomputable section
namespace MoulinMajority.ByteBlame.Finding
open Classical Finset Shared.Games Moulin.Proof Common MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.Linking.Mch MoulinMajority.ByteBlame.Road
open Common.Hop (val)
open Common.Hop (val_ret val_draw val_ask)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open scoped ENNReal
variable {G : Setup} {α β Q : Type} {R : Q → Type}

def unmark : (x : Q ⊕ Mark G) → Prog Q R (Two R Mark.Reply x)
  | .inl z => .ask z .ret | .inr .begin => .ret () | .inr (.nu ..) | .inr .dr => fresh 64
def eraseH (p : HubM G β) : Coordinator G β := fun s => (p s).via unmark
theorem erase_bind (p : HubM G α) (f : α → HubM G β) : eraseH (p >>= f) = eraseH p >>= fun a => eraseH (f a) :=
  funext fun _ => Hop.via_bind ..
theorem hub_congr {p : Coordinator G α} {f f' : α → Coordinator G β} (h : ∀ a, f a = f' a) : p >>= f = p >>= f' := congrArg _ (funext h)
theorem hub_assoc {γ : Type} (p : Coordinator G α) (f : α → Coordinator G β) (f' : β → Coordinator G γ) : p >>= f >>= f' = p >>= fun a => f a >>= f' :=
  funext fun _ => Law.bind_assoc ..
theorem erase_begin (f : Unit → Coordinator G β) : eraseH (mark .begin) >>= f = f () := rfl
theorem erase_pure (b : β) : eraseH (pure b : HubM G β) = pure b := rfl
theorem via_up (p : Prog Q R β) : (p.via (R' := Two R (Mark.Reply (G := G))) fun z => .ask (.inl z) .ret).via unmark = p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)
theorem erase_up (p : Coordinator G β) : eraseH (up p) = p := funext fun s => via_up (p s)
theorem erase_map (f : α → β) (p : HubM G α) : eraseH (f <$> p) = f <$> eraseH p := funext fun _ => Hop.via_map ..
theorem erase_ite (c : Prop) [Decidable c] (p q : HubM G β) : eraseH (if c then p else q) = if c then eraseH p else eraseH q := by
  split_ifs <;> rfl
theorem erase_early (key task) : ∀ (p : PreCommit G (PrepResult G)) l h v r c, eraseH (earlyM key task p l h v r c) = coordBeforeCommit key task p l h v r c := by
  intro p
  induction p with
  | done κ => intros; rfl
  | fail => intros; simp only [earlyM, coordBeforeCommit, erase_map, erase_up]
  | ask x => exact x.elim
  | send m f ih =>
    intro l h v r c
    simp only [earlyM, coordBeforeCommit, erase_bind, erase_up, erase_ite, erase_pure, ih]
    congr 1; funext y; congr 1
    by_cases n1 : l.n = 1
    · simp only [n1, true_or, if_true]; rfl
    by_cases n2 : l.n = 2
    · simp only [n2, or_true, if_true]; rfl
    simp only [n1, n2, or_self, if_false]
theorem erase_batch (a S i K n) : eraseH (batchM (G := G) a S i K n) = batch a S i K n := by
  simp only [batchM, batch, erase_bind, erase_up, erase_early]
  congr 1; funext A
  refine (hub_assoc ..).trans (hub_congr fun im => hub_congr fun y => (erase_begin _).trans (hub_congr fun e => ?_))
  rcases e with e | ⟨κ, l, h, c⟩; · rfl
  exact erase_up _
theorem erase_life (a K) : ∀ n p, eraseH (lifeM (G := G) a K n p) = lifetime a K n p := by
  intro n; induction n with
  | zero => intro; rfl
  | succ n ih =>
    intro p; simp only [lifeM, lifetime, erase_bind, erase_up]
    congr 1; funext x
    rcases p.pick a.key.committee x.search with ⟨p, _ | _ | ⟨i, S⟩⟩ <;> first | rfl | simp only [erase_bind, erase_batch, ih, erase_pure]
theorem erase_top (n : ℕ) : eraseH (topM (G := G) n) = Road.top n := by
  simp only [topM, Road.top, erase_bind, erase_up, erase_life, erase_pure]
variable (k : Kit G) (g : Fix') (N : ℕ)
theorem val_unmark (P : α → Flagged G → Prop) (p : Marked G α) : ∀ τ ω, Hop.val (onMach k g N) (fun a τ => flag (P a τ.1)) p (τ, ω) =
    Hop.val (fun y τ => fixed g (hostW k y τ)) (fun a τ => flag (P a τ)) (p.via unmark) τ := by
  induction p with
  | ret a => intro τ ω; rw [val_ret]; exact (val_ret (fun y τ => fixed g (hostW k y τ)) (fun a τ => flag (P a τ)) a τ).symm
  | draw q f ih => intros; rw [val_draw]; exact (congrArg _ (funext fun b => ih b _ _)).trans (val_draw ..).symm
  | ask x f ih =>
    intro τ ω; rw [val_ask]
    rcases x with x | _ | _ | _
    · simp only [onMach, kept, Key.avg_map]; exact (congrArg _ (funext fun r => ih _ _ _)).trans (val_ask (fun y τ => fixed g (hostW k y τ)) _ x (fun y => (f y).via unmark) τ).symm
    · simp only [onMach, kept, Key.avg_map, Mark.law, avg_pure]; exact ih _ _ _
    all_goals
      simp only [onMach, kept, Key.avg_map, Mark.law]
      exact (congrArg _ (funext fun r => ih _ _ _)).trans (val_draw _ _ (unif Dig) (fun y => (f (List.ofFn y)).via unmark) τ).symm
section
variable {γ σ Q' : Type} {R' : Q' → Type}
theorem serve_ask (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (f : R x → Prog Q R β) (s : σ) :
    (Prog.ask x f).serve h s = h x s >>= fun r => (f r.1).serve h r.2 := rfl
theorem bind_map' (f : α → β) (p : Prog Q R α) (f' : β → Prog Q R γ) : (f <$> p) >>= f' = p >>= fun a => f' (f a) := Law.map_bind ..
theorem map_bind' (f : β → γ) (p : Prog Q R α) (f' : α → Prog Q R β) : f <$> (p >>= f') = p >>= fun a => f <$> f' a := Law.bind_assoc ..
theorem map_map' (f : β → γ) (f' : α → β) (p : Prog Q R α) : f <$> f' <$> p = (fun a => f (f' a)) <$> p := Law.map_bind ..
end
end MoulinMajority.ByteBlame.Finding
