import Rime.Proof.Recorded.Last
open Common.Hop
noncomputable section
namespace Rime.Recorded
open Classical Finset Function Shared.Games Common
variable {G : Setting} {T : Signer G} {ℓ : Line} {W : World ℓ.n}
attribute [local irreducible] cells choose
def Sound (F : Bytes → Out) (n : Note G) : Prop := ∀ ct pts, n = .answer ct pts → ∀ y ∈ pts, take 48 (F y.2) ≠ zero
theorem pick_head {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {hash : Bytes → Prog Z V Out} {A t hidden mu w p}
    (h : Hop.eval g (steer hash A t hidden mu w) = some p) : p.ctilde = take 48 (Hop.eval g (hash p.point)) := by
  simp only [steer, eval_bind, eval_pure, eval_each, eval_map] at h
  obtain ⟨j, -, e⟩ := Option.map_eq_some_iff.1 h; rw [← e]
theorem noDraw_steer {Z : Type} {V : Z → Type} {hash : Bytes → Prog Z V Out} (h : ∀ y, NoDraw (hash y)) (A t hidden mu w) :
    NoDraw (steer hash A t hidden mu w) :=
  noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_bind (noDraw_each fun _ => noDraw_map _ (h _)) fun _ => noDraw_pure _
theorem sound_step (τ : (x : Ask (Open.setting ℓ W) (Open.Point ℓ W)) → x.Reply Open.Point.Ans) (g a room x s) :
    Ends τ (Open.step g a room x s) fun r => ∀ n ∈ r.2.2, Sound (fun y => τ (.f y)) n := by
  have none' {β : Type} (b : β) (s' : Open.Link ℓ W) : ∀ n ∈ ((b, s', []) : β × _ × List (Note (Open.setting ℓ W))).2.2,
    Sound (fun y => τ (.f y)) n := fun _ h => by cases h
  cases x with
  | offer =>
    rw [Open.step]
    exact ends_ite (ends_then fun _ => ends_pure (by simp [Sound])) (ends_pure (none' _ _))
  | commit u salt S =>
    rw [Open.step]
    split
    · exact ends_ite (ends_then fun _ => ends_ite (ends_then fun _ => ends_pure (by simp [Sound])) (ends_pure (by simp [Sound])))
        (ends_pure (none' _ _))
    · exact ends_pure (none' _ _)
  | reveal u pick cms sealed ctx M =>
    rw [Open.step]
    split
    · refine ends_ite (ends_then fun _ => ends_ite (ends_then fun _ => ends_then fun _ => ends_ite (ends_then fun _ =>
        ends_pure ?_) (ends_pure (none' _ _))) (ends_pure (none' _ _))) (ends_pure (none' _ _))
      generalize W.identity.sign _ _ _ _ = o
      cases o <;> simp [Sound]
    · exact ends_pure (none' _ _)
  | sign u sd sig =>
    rw [Open.step]
    split
    · refine ends_ite (ends_then fun _ => ends_ite (ends_bind (ends_eval (noDraw_each fun _ => noDraw_steer (fun _ => noDraw_call _) ..))
        fun p hp => ends_then fun _ => ends_then fun _ => ends_then fun _ => ends_pure ?_) (ends_pure (none' _ _))) (ends_pure (none' _ _))
      intro n hn ct pts e y hy
      rw [List.mem_singleton.1 hn] at e
      cases e
      obtain ⟨m, -, hm⟩ := List.mem_filterMap.1 hy
      obtain ⟨x, hx, hm⟩ := Option.bind_eq_some_iff.1 hm
      split_ifs at hm with z
      cases hm
      rw [hp, Open.picks, eval_each] at hx
      have := pick_head τ hx
      exact fun k => z (this.trans k)
    · exact ends_pure (none' _ _)
theorem noDraw_held (a : Held G) (x : Ask G T.P) : NoDraw (a.answer (T := T) x) := by
  cases x <;> first | exact noDraw_call _ | exact noDraw_pure _
theorem log_step {P : Note G → Prop} (τ : (z : Ora T) → z.Ans)
    (h : ∀ g (a : Held G) room x s, Ends (fun z => Hop.eval τ (a.answer z)) (T.step g a.toShare room x s) fun r => ∀ n ∈ r.2.2, P n)
    (x : Call T) (s : State T) (hs : ∀ e ∈ s.log, P e.2.2) : Ends τ (answer x s) fun r => ∀ e ∈ r.2.log, P e.2.2 := by
  cases x with
  | request n l x =>
    rw [answer]
    split
    · refine ends_map (P := fun r => ∀ n ∈ r.2.2, P n) (fun r hr => ?_) fun r hr e he => ?_
      · rw [fixed_via (noDraw_held _)] at hr; exact h _ _ _ _ _ r hr
      · rcases List.mem_append.1 he with he | he
        · obtain ⟨n, hn, rfl⟩ := List.mem_map.1 he; exact hr n hn
        · exact hs e he
    · exact ends_pure hs
  | name p => rw [answer]; exact ends_pure (by split_ifs <;> exact hs)
  | ora z => rw [answer]; exact ends_map (ends_any _) fun _ _ => hs
  | away i x => rw [answer]; exact ends_ite (ends_map (ends_any _) fun _ _ => hs) (ends_pure hs)
  | start i => rw [answer]; split; exacts [ends_ite (ends_map (ends_any _) fun _ _ => hs) (ends_pure hs), ends_pure hs]
  | step m r => rw [answer]; split; exacts [ends_then fun _ => ends_map (ends_any _) fun _ _ => hs, ends_pure hs]
  | recover i r => rw [answer]; split; exacts [ends_ite (ends_then fun _ => ends_map (ends_any _) fun _ _ => hs) (ends_pure hs), ends_pure hs]
theorem mem_under {log : List (Dig × Party G × Note G)} {gid e} (h : e ∈ under log gid) : ∃ d, (d, e) ∈ log := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h; exact ⟨x.1, (List.mem_filter.1 hx).1⟩
theorem opens : Open := fun ℓ W A => by
  rw [old_eq, new_eq]
  have (z : Ora (Open.signer ℓ W)) : Countable z.Ans := countable_ora (fun x => by cases x <;> infer_instance) z
  refine last_le₂ _ (fun τ s => ∀ e ∈ s.log, Sound (fun y => τ (.f y)) e.2.2)
    (fun _ => ends_then fun _ => ends_then fun _ => ends_pure fun _ h => by cases h)
    (fun τ x s => log_step τ (fun g a room x s => sound_step _ g _ room x s) x s)
    (noDraw_ending (n_new _)) (noDraw_ending (n_old _)) (fun τ f s i e => ?_) A
  obtain ⟨p, hp, g, hg, e⟩ := (eval_ending τ).1 e
  obtain ⟨c, v, w⟩ := (eval_new τ).1 e
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 v
  refine (eval_ending τ).2 ⟨p, hp, g, hg, (eval_old τ).2 ⟨c, x, hx, fun ⟨S, ct, k, b, j, hj, pts, hg', hk⟩ => w ⟨?_, S, ct, k, b, j, hj,
    pts, x, hg', hk, (mem_heads τ).2 ⟨mem_points hg' hk, head_point τ hx⟩⟩⟩⟩
  obtain ⟨d, hd⟩ := mem_under hg'
  rw [head_point τ hx]
  exact i _ hd ct pts rfl _ hk
end Rime.Recorded
