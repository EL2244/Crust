import Gyre.Records.Late.Proof.StepRelease
/-! # The step of a release, with the shares that a resharing sends -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
open Gyre.Engine (Twin Valid)
open scoped BigOperators ENNReal
variable {p : Setup} {κ : Kinds p} {F : Format κ} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {Q σ σ' : Type} {R : Q → Type}

variable (Γ H E) in
/-- Process `n` stands where its resharing sends the vector `v`. -/
structure Sends (s : State κ) (n : ℕ) (x : Proc κ) (b : κ.Digest × Hellos κ) (V : Seen κ) (v : List Fq) (c : κ.Context) (a : κ.Digest) :
    Prop where
  proc : s.procs[n]? = some x
  batch : x.batch = some b
  live : x.halted = false
  seen : x.seen = some V
  job : x.job = .reshare c a
  node : ∃ k, (place Γ H E s x).1 = .tell v k
def lateSend (T : (x : In κ) → x.Out) (F : Format κ) (s : State κ) (n : ℕ) (x : Proc κ) (sid : κ.Digest) (V : Seen κ) (v : List Fq) :
    State κ := { lateGive T F s n x sid V true 0 true [] with gifts := s.gifts ++ [((x.party, sid, V.V), v)] }
theorem late_sends (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ))
    {x b V v c a} (h : Sends Γ H E s n x b V v c a) :
    (drive F Γ H E hook ω (.release n) s z).serve (resolveT F T) l =
      pure (((p.C ∩ (κ.next c).members).toList.flatMap (slice v), lateSend T F s n x b.1 V v, z), giveLog T F V true [] l) := by
  obtain ⟨hx, hb, hh, hV, hj, k, hc⟩ := h
  rcases hp : place Γ H E s x with ⟨c', lk⟩
  rw [hp] at hc
  obtain rfl : c' = _ := hc
  simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, hh, hV]
  split
  swap
  · rename_i e; exact absurd hj (e _ _)
  rename_i e
  obtain ⟨rfl, rfl⟩ := Job.reshare.inj (hj.symm.trans e)
  simp only [serve_seq, bind_map_left, hash, serve_call, resolveT_datum, pure_bind, serve_pure, serve_map, map_pure, lateSend, lateGive,
    giveLog, Proc.gave, hb, hh, if_true, true_and, ite_not]
  split_ifs <;> rfl
theorem late_idle (hook : Hook κ Q R σ) (ω : Draws κ) {n : ℕ} {s : State κ} (z : σ) (T : (x : In κ) → x.Out) (l : List (Entry κ))
    (h : ¬ ∃ x b V v note told, Gives Γ H E s n x b V v note told) (h' : ¬ ∃ x b V v c a, Sends Γ H E s n x b V v c a) :
    (drive F Γ H E hook ω (.release n) s z).serve (resolveT F T) l = pure (([], s, z), l) := by
  cases hx : s.procs[n]? with
  | none => simp [drive, Move.proc, hx]
  | some x =>
    cases hb : x.batch with
    | none => simp [drive, Move.proc, hx, hb]
    | some b =>
      rcases hp : place Γ H E s x with ⟨c, lk⟩
      cases hh : x.halted <;> cases hV : x.seen <;> cases c <;> simp only [drive, Move.proc, hx, hb, Option.elim, step, hp, hh, hV] <;>
        try rfl
      · exact absurd ⟨x, b, _, _, _, false, hx, hb, hh, hV, .inl ⟨rfl, _, by rw [hp]⟩, nofun⟩ h
      · by_cases hj : ∃ c a, x.job = .reshare c a
        · obtain ⟨c, a, hj⟩ := hj
          exact absurd ⟨x, b, _, _, c, a, hx, hb, hh, hV, hj, _, by rw [hp]⟩ h'
        · exact absurd ⟨x, b, _, _, _, true, hx, hb, hh, hV, .inr ⟨rfl, rfl, _, by rw [hp]⟩, fun _ c a e => hj ⟨c, a, e⟩⟩ h
theorem sends_blank (G : Γ.Good) {s : State κ} {n x b V v c a} (h : Sends Γ H E s n x b V v c a) :
    ∃ v', Sends Γ H E s.blank n x.blank b V v' c a := by
  obtain ⟨k, hc⟩ := h.node
  obtain ⟨v', k', hc', -⟩ := (shape_cases (place_blank (H := H) (E := E) G s x).1.symm).2.2.2.2.1 _ _ hc
  exact ⟨v', blank_at h.proc, h.batch, h.live, h.seen, h.job, k', hc'⟩
theorem sends_of_blank (G : Γ.Good) {s : State κ} {n y b V v c a} (h : Sends Γ H E s.blank n y b V v c a) :
    ∃ x v', Sends Γ H E s n x b V v' c a := by
  obtain ⟨x, hx, rfl⟩ : ∃ x, s.procs[n]? = some x ∧ x.blank = y := by simpa using h.proc
  obtain ⟨k, hc⟩ := h.node
  obtain ⟨v', k', hc', -⟩ := (shape_cases (place_blank (H := H) (E := E) G s x).1).2.2.2.2.1 _ _ hc
  exact ⟨x, v', hx, h.batch, h.live, h.seen, h.job, k', hc'⟩
theorem send_blank (T T' : (x : In κ) → x.Out) (hd : ∀ a, digest F T' a = digest F T a) (s : State κ) (n x sid V v v') :
    (lateSend T' F s.blank n x.blank sid V v').blank = (lateSend T F s n x sid V v).blank := by
  unfold lateSend
  rw [give_blank T T' hd]
  simp [State.blank, List.map_map, Function.comp_def]
theorem engine_sends (hook : Reshare.Hook p Q R σ) (ω : Coins p) {n : ℕ} {s : Reshare.State p} (z : σ) {x : Reshare.Proc p}
    {M v k old new} (hx : s.procs[n]? = some x) (hM : x.members = some M) (hh : x.halted = false) (hj : x.task.kind = .reshare old new)
    (hc : (Reshare.node Γ H E ω s (x.task, M) x.party x.view).1 = .tell v k) :
    Reshare.answer Γ H E hook ω (.release n) (s, z) =
      pure ((p.C ∩ new.members).toList.flatMap (slice v), engineGive s n x (x.task, M) true 0 true [], z) := by
  simp only [Reshare.answer, Reshare.Move.proc, hx, hM, Option.elim]
  unfold Reshare.step; dsimp only
  rcases hn : Reshare.node Γ H E ω s (x.task, M) x.party x.view with ⟨c, lk⟩
  rw [hn] at hc
  obtain rfl : c = _ := hc
  simp only [hh, Bool.false_eq_true, if_false, hj, engineGive, if_true, true_and, ite_not]

theorem step_sends (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ)
    (hf : Facts F Γ H E ν ρ) (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ')
    {Z : State κ → σ → σ' → Prop} {s : State κ} {s' : Reshare.State p} {z z'} (hi : Inv ν s) (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s')
    (hZm : ∀ t, s.log <:+ t.log → (∀ (n : ℕ) x, s.procs[n]? = some x → ∃ y, t.procs[n]? = some y ∧ x.Grows y) → Z t z z')
    {n x b V v c a} (h : Sends Γ H E s n x b V v c a) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.release n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.release n)) (s.blank, s', z')) := by
  rw [hostL_eq hF, hostE_eq]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t)]
  obtain ⟨v', h'⟩ := sends_blank G h
  have hxm := List.mem_of_getElem? h.proc
  obtain ⟨obj, hlist, -⟩ := hi.joined x hxm b.1 b.2 h.batch
  have hsid := sid'_eq hf (log_sub hu hlist)
  have hen := engine_node hf hr hu hi hS.2.2.1 h.proc h.batch
  obtain ⟨k, hc⟩ := h.node
  obtain ⟨hch, -⟩ := hi.tested x hxm b h.batch V h.seen
  have hpv : (proc' ρ x).view = viewAt ρ V.V := by
    simp [proc'_view, h.seen, viewAt_of hf hi hu hxm h.batch h.seen (List.prefix_refl _) hch]
  have eng := engine_sends (Γ := Γ) (H := H) (E := E) hook' ω z' (engine_at hr h.proc) (M := members ρ b.1) (v := v) (k := k)
    (old := nameOf ρ a) (new := κ.next c) (by simp [h.batch]) h.live (by simp [h.job, task']) ((congrArg Prod.fst hen).trans hc)
  rw [late_sends _ _ _ _ _ h, late_sends _ _ _ _ _ h']
  have e1 := send_blank (table ρ F Γ H E g) _ (digest_table0 ρ g) s n x b.1 V v v'
  have hlen : ∀ l, ¬ ({ lateSend (table0 F ρ Γ H E g) F s.blank n x.blank b.1 V v' with log := l } : State κ).blank.gifts.length =
      s.blank.gifts.length := fun l => by simp [State.blank, lateSend]
  simp only [serve_pure, map_pure, pure_bind, Move.proc, hlen, if_false, serve_map, move, serve_call, engineHost, eng, via_pure]
  refine .ret fun hU => ⟨Prod.ext rfl (faces_of_blank G e1 n).symm, (log_blank _ _).trans (by rw [e1]; rfl), rel_log ?_ _,
    hZm _ ((List.suffix_cons _ _).trans (List.suffix_append _ _)) (grows_set h.proc ⟨rfl, rfl, rfl, rfl, fun _ h => ⟨h, rfl⟩, fun V' hV' => ?_⟩)⟩
  · have base := give_rel hp hS hf (table ρ F Γ H E g) hi hu hr h.proc h.batch h.seen true 0 true [] (by
      rcases hU with hU | hU <;> exact hU.1.subset (List.mem_append_right _ (List.mem_cons_self ..)))
    rw [proc'_task, ← hsid]
    refine ⟨base.procs, base.said, base.disclosed, base.disk, base.first, base.own, base.points, fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact base.gifts y hy
    · rw [List.mem_singleton.1 hy]
      show v = (Reshare.node Γ H E ω s' (sid' ρ b.1) x.party (viewAt ρ V.V)).1.sent
      rw [hsid, ← hpv, hen, hc]; rfl
  · rw [h.seen] at hV'; cases hV'
    exact ⟨_, rfl, rfl, rfl, List.prefix_append _ _, rfl, rfl⟩

theorem step_release (hp : p.N ≤ 2 ^ 20) (hF : ∀ a, NoDraw (F.code a)) (G : Γ.Good) {ν} {ρ : Record κ} (hS : Sane ν ρ)
    (hf : Facts F Γ H E ν ρ) (g : Tables κ) (ω : Coins p) (hook : Hook κ Q R σ) (hook' : Reshare.Hook p Q R σ')
    {Z : State κ → σ → σ' → Prop} (hfit : Fitting Γ H E ρ (ω, ν) hook hook' Z) {s : State κ} {s' : Reshare.State p} {z z'} (hi : Inv ν s)
    (hu : Under ρ s) (hr : Rel Γ H E ρ ω s s') (hZ : Z s z z') (n : ℕ) :
    Twin (StepRel Γ H E ρ ω Z) (hostL F Γ H E (table ρ F Γ H E g) hook (ω, ν) (.inr (.release n)) (s, z))
      (hostE F Γ H E ρ g hook' (ω, ν) (.inr (.release n)) (s.blank, s', z')) := by
  by_cases hg : ∃ x b V v note told, Gives Γ H E s n x b V v note told
  · obtain ⟨x, b, V, v, note, told, h⟩ := hg
    exact step_gives hp hF G hS hf g ω hook hook' hfit hi hu hr hZ h
  by_cases hs : ∃ x b V v c a, Sends Γ H E s n x b V v c a
  · obtain ⟨x, b, V, v, c, a, h⟩ := hs
    exact step_sends hp hF G hS hf g ω hook hook' hi hu hr (fun t e e' => hfit.2.1 s t z z' e e' hZ) h
  rw [hostL_eq hF, hostE_eq]
  simp only [translate, serve_seq]
  rw [shadow_move hF g ν _ (fun y t => engine_own g hook' ω y t) (fun y t => engine_hash g hook' ω y t), late_idle _ _ _ _ _ hg hs,
    late_idle _ _ _ _ _ (fun ⟨_, b, V, _, note, told, h⟩ => hg ((gives_of_blank G h).elim fun x h' => h'.elim fun v' h'' =>
      ⟨x, b, V, v', note, told, h''⟩)) fun ⟨_, b, V, _, c, a, h⟩ => hs ((sends_of_blank G h).elim fun x h' => h'.elim fun v' h'' =>
      ⟨x, b, V, v', c, a, h''⟩)]
  have hlen : s.blank.blank.gifts.length = s.blank.gifts.length := by rw [State.blank_blank]
  simp only [serve_pure, map_pure, pure_bind, Move.proc, faces_blank G, hlen, if_true]
  exact .ret fun _ => ⟨rfl, State.blank_blank s, hr, hZ⟩
end Gyre.Records.Late
