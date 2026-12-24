import MoulinMajority.Proof.CallWireFrame
import MoulinMajority.WithoutKeyFile.Proof.RealNMoves
open MoulinMajority.Linking MoulinMajority.Linking.Keep MoulinMajority.WithoutKeyFile.ByteMove.Tie
noncomputable section
namespace MoulinMajority.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority.WithoutKeyFile MoulinMajority.WithoutKeyFile.Approvals.Core MoulinMajority.ByteBlame.Road
variable {G : Setup} {α β : Type} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' σ'' σ₀ : Mach G}

variable (k g) in
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Paths (P : β → Mach G → Prop) : Prog (Vault G) Vault.Reply β → Mach G → Prop
  | .ret b, σ => P b σ
  | .draw _ f, σ => ∀ b, Paths P (f b) σ
  | .ask x f, σ => ∀ y σ', Does k g x σ y σ' → Paths P (f y) σ'
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Paths.mono {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Paths k g P p σ) (u : ∀ b σ, P b σ → P' b σ) :
    Paths k g P' p σ := by
  induction p generalizing σ with
  | ret b => exact u _ _ h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun y σ' d => ih y (h y σ' d)
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Paths.bind {P : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply α} {f : α → Prog (Vault G) Vault.Reply β}
    (h : Paths k g (fun a σ' => Paths k g P (f a) σ') p σ) : Paths k g P (p.bind f) σ := by
  induction p generalizing σ with
  | ret b => exact h
  | draw q f ih => exact fun b => ih b (h b)
  | ask x f ih => exact fun y σ' d => ih y (h y σ' d)
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.runs_and {P P' : β → Mach G → Prop} {p : Prog (Vault G) Vault.Reply β} (h : Runs k g P p σ) (h' : Paths k g P' p σ) :
    Runs k g (fun b σ => P b σ ∧ P' b σ) p σ := by
  induction p generalizing σ with
  | ret b => exact ⟨h, h'⟩
  | draw q f ih => exact fun b => ih b (h b) (h' b)
  | ask x f ih => exact ⟨h.1, fun y σ' d e => ih y (h.2 y σ' d e) (h' y σ' d)⟩

structure _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Rest (σ σ' : Mach G) : Prop where
  hashes : (lg σ).hashes ⊆ (lg σ').hashes
  flag : σ'.2.misstep = false → σ.2.misstep = false
  core : Sane σ.1.1 → Lasts σ.1.1 σ'.1.1 ∧ keys (lt σ') = keys (lt σ)
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Lasts.trans {z z' z'' : GameState G} (a : Lasts z z') (b : Lasts z' z'') : Lasts z z'' :=
  ⟨b.sane, List.Subset.trans a.tags b.tags, a.passed.trans b.passed⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Rest.refl : Rest σ σ := ⟨List.Subset.refl _, id, fun i => ⟨.refl i, rfl⟩⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Rest.trans (a : Rest σ σ') (b : Rest σ' σ'') : Rest σ σ'' := ⟨List.Subset.trans a.hashes b.hashes, a.flag ∘ b.flag, fun i =>
  let ⟨u, v⟩ := a.core i; let ⟨u', v'⟩ := b.core u.sane; ⟨u.trans u', v'.trans v⟩⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.does_flag {x y} (d : Does k g x σ y σ') (n : σ'.2.misstep = false) : σ.2.misstep = false ∧ σ.2.Steps σ.1.1 x := by
  rw [d.2] at n; simpa [Watch.note] using n
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.does_rest (ok : k.Ok) {x y} (d : Does k g x σ y σ') (n : ∀ l r p, x ≠ .step l r p) :
    Rest σ σ' ∧ ((∀ a, ¬ touch x a) → lt σ' = lt σ) := by
  have same (e : σ'.1.1 = σ.1.1) : (Sane σ.1.1 → Lasts σ.1.1 σ'.1.1 ∧ keys (lt σ') = keys (lt σ)) ∧ ((∀ a, ¬ touch x a) → lt σ' = lt σ) :=
    ⟨fun i => by unfold lt; rw [e]; exact ⟨.refl i, rfl⟩, fun _ => congrArg (·.2) e⟩
  suffices u : _ ∧ _ from ⟨⟨(Mch.low_grows k g d).1, fun c => (does_flag d c).1, u.1⟩, u.2⟩
  have e := d.1
  rcases x with z | _ | _ | ⟨j, t⟩ | ⟨c, ts, msg⟩ | ⟨l, r, p⟩ | l | ⟨l, b⟩ | ⟨x, free⟩
  exacts [same (congrArg (·.1) e), same (congrArg (·.1) e.1), same (congrArg (·.1) e.1),
    ⟨fun i => start_moves ok.1 i e.2, fun _ => (ByteBlame.Road.start_cases e.2).elim (fun u => congrArg (·.2) u.2) (·.2.1)⟩,
    ⟨fun i => wave_moves i e.2, fun u => (u _ rfl).elim⟩, (n _ _ _ rfl).elim, ⟨fun i => by
      have := e.2; rcases u : l.runBelow with e' | e' <;> rw [u] at this
      exacts [let ⟨_, v, _⟩ := this; stop_moves i v, (same this.1).1 i], fun u => (u _ rfl).elim⟩, same (congrArg (·.1) e), same e.1]
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.walk_paths (ok : k.Ok) {P : β → Prop} {p : Prog (Vault G) Vault.Reply β} (w : Walk (fun x => ∀ a, touch x a → False) P p) :
    Paths k g (fun b σ' => P b ∧ Rest σ σ' ∧ lt σ' = lt σ) p σ := by
  induction p generalizing σ with
  | ret b => exact ⟨w, .refl, rfl⟩
  | draw q f ih => exact fun b => ih b (w b)
  | ask x f ih =>
    intro y σ' d
    obtain ⟨a, b⟩ := does_rest ok d (by rintro l r p rfl; exact w.1 _ rfl)
    exact (ih y (w.2 y)).mono fun _ _ u => ⟨u.1, a.trans u.2.1, u.2.2.trans (b w.1)⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.does_step (ok : k.Ok) {l r p y} (d : Does k g (.step l r p) σ y σ') (n : σ'.2.misstep = false) (i : Sane σ.1.1) (pl : r.request.1 = []) :
    Lasts σ.1.1 σ'.1.1 ∧ (keys (lt σ') = keys (lt σ) ∨ (lt σ').runs.length = (lt σ).runs.length ∧ ∃ (e : ℕ) (a : OnlineRun G) (key : KeyInfo),
      l.runBelow = .inr e ∧ (lt σ').runs[e]? = some a ∧ keys (lt σ') = (a.party, key) :: keys (lt σ) ∧ Stored (lt σ').tags a.party a.transcript key) := by
  have st := (does_flag d n).2
  have mv := d.1.2
  simp only [Watch.Steps] at st
  rcases u : l.runBelow with e | e <;> rw [u] at st mv
  · obtain ⟨_, _, _, mv⟩ := mv
    obtain ⟨a, ma, -, -, -, -, len, -, -, one, -⟩ := st
    refine (reply_moves ok.1 i pl (fun a' m z => ?_) mv).imp_right .inl
    cases ma.symm.trans m
    exact (one (by rw [len, z]; rfl)).1
  · exact (next_moves i pl st mv).imp_right fun v => v.imp_right fun ⟨w, a, key, x⟩ => ⟨w, e, a, key, rfl, x⟩

def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Adds (s₀ : Wires G) (σ₀ : Mach G) (s : Wires G) (σ : Mach G) : Prop := (lg σ₀).hashes ⊆ (lg σ).hashes ∧
  (σ.2.misstep = false → Sane σ₀.1.1 → Lasts σ₀.1.1 σ.1.1 ∧ (s.stored = s₀.stored ∧ keys (lt σ) = keys (lt σ₀) ∨
    ∃ l ∈ s.links, ∃ (e : ℕ) (a : OnlineRun G) (key : KeyInfo), l.runBelow = .inr e ∧ (lt σ).runs[e]? = some a ∧
      s.stored = (l.party, l.digest, key, l.keys) :: s₀.stored ∧ keys (lt σ) = (a.party, key) :: keys (lt σ₀) ∧ Stored (lt σ).tags a.party a.transcript key))
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Held' (s₀ s : Wires G) : Prop := s.stored = s₀.stored ∧ s₀.links.length ≤ s.links.length
variable (k g s₀ σ₀) in
def _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.Go (p : W G β) : Prop := ∀ s σ, Held' s₀ s → Rest σ₀ σ → Paths k g (fun y σ' => Adds s₀ σ₀ y.2 σ') (p s) σ
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.adds_rest (h : s.stored = s₀.stored) (u : Rest σ₀ σ) : Adds s₀ σ₀ s σ := ⟨u.hashes, fun _ i => (u.core i).imp_right fun e => .inl ⟨h, e⟩⟩
variable (ok : k.Ok)
include ok
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.go_pres {p : W G β} {R} (h : Pres (fun _ => False) (Held' s₀) p R) : Go k g s₀ σ₀ p := fun s _ i u =>
  (walk_paths ok (h s i)).mono fun _ _ v => adds_rest v.1.1.1 (u.trans v.2.1)
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.go_bind {p : W G α} {f : α → W G β} {R} (h : Pres (fun _ => False) (Held' s₀) p R) (u : ∀ a, R a → Go k g s₀ σ₀ (f a)) :
    Go k g s₀ σ₀ (p >>= f) := fun s _ i v => Paths.bind ((walk_paths ok (h s i)).mono fun y _ w => by
  rcases y with ⟨_ | a, s'⟩
  exacts [adds_rest w.1.1.1 (v.trans w.2.1), u a (w.1.2 a rfl) s' _ w.1.1 (v.trans w.2.1)])
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.go_down {x : Vault G} {f : x.Reply → W G β} (n : ∀ l r p, x ≠ .step l r p) (u : ∀ y, Go k g s₀ σ₀ (f y)) :
    Go k g s₀ σ₀ (down x >>= f) := fun s _ i v y _ d => u y s _ i (v.trans (does_rest ok d n).1)
omit ok in
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.held_set (c) (s : Wires G) (l) (h : Held' s₀ s) : Held' s₀ { s with links := s.links.set c l } := ⟨h.1, by simpa using h.2⟩
omit ok in
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.held_add (s : Wires G) (l) (h : Held' s₀ s) : Held' s₀ { s with links := s.links ++ [l] } := ⟨h.1, h.2.trans (by simp)⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.put_paths {l : Link G} {c x} (lt' : c < s.links.length) : Paths k g (fun y σ' => y.2.stored = s.stored ∧
    (∃ b op, { l with last := b, isOpen := op } ∈ y.2.links) ∧ Rest σ σ' ∧ lt σ' = lt σ) (l.put c x s) σ := by
  cases x with
  | sent b =>
    exact (walk_paths ok (pres_message (I := (· = { s with links := s.links.set c _ })) b _ rfl)).mono fun y _ u => by
      rw [u.1.1]; exact ⟨rfl, ⟨_, _, List.mem_set lt' _⟩, u.2⟩
  | _ => exact ⟨rfl, ⟨_, _, List.mem_set lt' _⟩, .refl, rfl⟩
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.store_paths {l : Link G} {c x new} (lt' : c < s.links.length) : Paths k g (fun y σ' => y.2.stored = new ++ s.stored ∧
    (∃ b op, { l with last := b, isOpen := op } ∈ y.2.links) ∧ Rest σ σ' ∧ lt σ' = lt σ)
    ((modify (fun s => { s with stored := new ++ s.stored }) >>= fun _ => l.put c x : W G Bytes) s) σ :=
  put_paths ok (s := { s with stored := new ++ s.stored }) lt'
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.go_stepping {t c x s₁ common bad} {l : Link G} {a} (lt' : c < s₀.links.length) :
    Go k g s₀ σ₀ (stepping t c x s₁ common bad l a) := by
  intro s σ i v _ σ₁ d₁
  obtain ⟨rfl, rfl⟩ := look_eq d₁
  intro y σ₂ d₂ _ σ₃ d₃
  obtain ⟨rfl, rfl⟩ := look_eq d₃
  have hs := List.Subset.trans v.hashes (Mch.low_grows k g d₂).1
  have c' := lt'.trans_le i.2
  change Paths k g _ ((if (keys (lt σ₁)).length < (keys (lt σ₃)).length then modify _ >>= fun _ => Link.put _ c y else Link.put _ c y) s) σ₃
  split_ifs with u
  · refine (store_paths ok c').mono fun z σ' ⟨e₁, ⟨b, op, m⟩, w, e₂⟩ => ⟨List.Subset.trans hs w.hashes, fun n i₀ => ?_⟩
    obtain ⟨a₁, a₂⟩ := v.core i₀
    obtain ⟨b₁, b₂⟩ := does_step ok d₂ (w.flag n) a₁.sane rfl
    refine ⟨(a₁.trans b₁).trans (w.core b₁.sane).1, .inr ?_⟩
    obtain ⟨len, e, a, key, f₁, f₂, f₃, f₄⟩ := b₂.resolve_left fun f => by rw [f] at u; exact lt_irrefl _ u
    refine ⟨_, m, e, a, key, ?_, e₂ ▸ f₂, ?_, by rw [e₂, f₃, a₂], e₂ ▸ f₄⟩
    · simp only [after', List.length_map, len, lt_irrefl, if_false]; exact f₁
    · rw [e₁, ← i.1]; change ((keys (lt σ₃)).take 1).map _ ++ _ = _; rw [f₃]
      simp only [after', List.length_map, len, lt_irrefl, false_and, if_false]; rfl
  · refine (put_paths ok c').mono fun z σ' ⟨e₁, _, w, e₂⟩ => ⟨List.Subset.trans hs w.hashes, fun n i₀ => ?_⟩
    obtain ⟨a₁, a₂⟩ := v.core i₀
    obtain ⟨b₁, b₂⟩ := does_step ok d₂ (w.flag n) a₁.sane rfl
    refine ⟨(a₁.trans b₁).trans (w.core b₁.sane).1, .inl ⟨e₁.trans i.1, ?_⟩⟩
    rw [e₂, b₂.resolve_right fun ⟨_, _, _, _, _, _, f, _⟩ => u (by rw [f]; exact Nat.lt_succ_self _), a₂]
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.go_reply {l : Link G} {c common own} (lt' : c < s₀.links.length) : Go k g s₀ σ₀ (l.reply k c common own) := by
  have audit (x s bad rid) (l' : Link G) : Go k g s₀ σ₀ (auditing l.task c x s common bad rid l') := by
    unfold auditing; split_ifs
    exacts [go_bind ok pres_sec fun _ _ => go_stepping ok lt', go_stepping ok lt']
  have view (x s bad rid) : Go k g s₀ σ₀ (viewing k c x s common bad l rid) := go_bind ok pres_hash fun _ _ => by
    dsimp only; split_ifs
    exacts [go_bind ok (pres_keyed x s) fun _ _ => audit x s bad rid _, audit x s bad rid _]
  have test (x s) : Go k g s₀ σ₀ (testing k c x s common l) := go_bind ok (pres_spoiled x) fun bad _ => by
    split_ifs
    exacts [go_bind ok pres_hash fun _ _ => view x s bad _, view x s bad _]
  rw [reply_eq]
  refine go_bind ok pres_get fun s _ => go_bind ok pres_need fun _ _ => go_bind ok (pres_modify fun _ => held_set _ _ _) fun _ _ => ?_
  rcases l.cut common own with _ | x
  · exact go_pres ok (R := fun _ => True) pres_fail
  dsimp only [Option.elim]
  rcases x.listed l.party with _ | y
  exacts [test x s, go_bind ok (pres_entry _ _) fun _ _ => go_bind ok pres_need fun _ _ => test x s]
theorem _root_.MoulinMajority.WithoutKeyFile.ByteMove.Tie.answer_paths (x : ByteMove G) : Paths k g (fun y σ' => Adds s σ y.2 σ') (s.answer k x) σ := by
  have i : Held' s s := ⟨rfl, le_rfl⟩
  have idle {γ : Type} {p : Prog (Vault G) Vault.Reply (γ × Wires G)} (w : Walk (fun x => ∀ a, touch x a → False) (·.2 = s) p) :
      Paths k g (fun y σ' => Adds s σ y.2 σ') p σ := (walk_paths ok w).mono fun _ _ u => adds_rest (by rw [u.1]) u.2.1
  have fail : Go k g s σ (failure : W G Bytes) := go_pres ok (R := fun _ => True) pres_fail
  have out {p : W G Bytes} (h : Pres (fun _ => False) (Held' s) p) : Paths k g (fun y σ' => Adds s σ y.2 σ') (p s) σ :=
    go_pres ok h s σ i .refl
  have via {p : W G Bytes} (h : Go k g s σ p) : Paths k g (fun y σ' => Adds s σ y.2 σ') (p s) σ := h s σ i .refl
  rcases x with z | f | ⟨ρ, data⟩ | ⟨h, ct, y, a, b, lo, hi⟩ | ⟨j, data⟩ | ⟨c, common, own⟩ | c | ⟨c, data⟩ | ⟨y, n⟩ | ⟨c, o⟩
  · exact idle ⟨nofun, fun _ => rfl⟩
  · rcases f with f | ⟨w, y⟩ | ⟨a, b, c⟩
    · exact idle ⟨nofun, fun _ => rfl⟩
    · refine idle ⟨nofun, fun z => ?_⟩
      dsimp only; split_ifs
      exacts [⟨nofun, fun _ => rfl⟩, rfl]
    · exact idle ⟨nofun, fun _ => rfl⟩
  · exact out (pres_bind pres_get fun s' u => pres_bind pres_hash fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_ret)
  · refine out (pres_bind pres_get fun s' u => pres_bind (P := fun _ => True) ?_ fun _ _ => pres_bind pres_need fun _ _ =>
      pres_bind (pres_set u) fun _ _ => pres_sec)
    cases y <;> exact pres_hash
  · exact opening_rule k s (Pres (fun _ => False) (Held' s)) (fun q => Paths k g (fun y σ' => Adds s σ y.2 σ') (q s) σ)
      (fun f h => out (p := f s) h) pres_fail (fun _ _ h => pres_bind pres_need fun _ _ => h)
      (fun key _ h => pres_bind (pres_keyHash key) fun y _ => h y) fun _ _ _ _ _ => pres_launch held_add (held_set _)
  · show Paths k g _ ((match s.links[c]? with | some l => l.reply k c common own | _ => failure : W G Bytes) s) σ
    rcases e : s.links[c]? with _ | l
    exacts [fail s σ i .refl, go_reply ok (List.getElem?_eq_some_iff.1 e).1 s σ i .refl]
  · show Paths k g _ ((match s.links[c]? with
      | some l => need' l.isOpen >>= fun _ => modify (fun s => { s with links := s.links.set c { l with isOpen := false } }) >>= fun _ =>
          down (.abort l) >>= fun y => match y with | some y => pure y | _ => failure
      | _ => failure : W G Bytes) s) σ
    rcases e : s.links[c]? with _ | l
    · exact fail s σ i .refl
    refine via (go_bind ok pres_need fun _ _ => go_bind ok (pres_modify fun _ => held_set _ _ _) fun _ _ => go_down ok nofun fun y => ?_)
    cases y
    exacts [fail, go_pres ok pres_ret]
  · rw [Wires.answer, act]
    refine via (go_bind ok pres_get fun s' i' => ?_)
    split
    swap; · exact fail
    split
    swap; · exact fail
    refine go_bind ok pres_need fun _ _ => go_down ok nofun fun _ => go_down ok nofun fun y => ?_
    split
    swap; · exact fail
    exact go_pres ok (pres_bind pres_hash fun _ _ => pres_bind (pres_set (held_add _ _ i')) fun _ _ => pres_put (held_set _) _)
  · exact out (pres_bind pres_sec fun _ _ => pres_ret)
  · refine out (pres_bind pres_get fun s' _ => ?_)
    split
    swap; · exact pres_fail
    exact pres_bind pres_need fun _ _ => pres_bind (pres_mapM _ fun _ => pres_sec) fun _ _ => pres_ret
end MoulinMajority.ByteMove.Tie
