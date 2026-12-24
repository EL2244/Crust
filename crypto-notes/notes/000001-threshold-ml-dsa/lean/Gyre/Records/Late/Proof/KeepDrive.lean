import Gyre.Records.Late.Proof.KeepStep
/-! # Starts, deals and newcomers keep the invariant, and so does every move -/
noncomputable section
namespace Gyre.Records.Late
open Common Gyre.Circuit Classical Finset Prog
open Gyre.Engine (Setup Party Poly Rows total trim Header Event View Members Plan Statement Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee Name Task Sid HashIn PadIn Ask program tape slice pick dealt)
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {ν : Fin p.procs → κ.Digest} (T : (x : In κ) → x.Out)

/-- A deal. -/
theorem kept_deal (hν : Function.Injective ν) {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {M : Hellos κ} {obj : Finset (Party p × Party p)} (k : Head κ)
    (hc : x.batch = none ∧ M x.party = some x.hello ∧ (∀ i, (M i).isSome → i ∈ x.job.com.members) ∧ x.job.com.T ≤ count M ∧
      count M ≤ x.job.com.T + x.job.com.f ∧ (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = x.job ∧ y.hello = m) ∧
      (∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C)) ∧ κ.sized (count M) k.digests)
    (sid a : κ.Digest) (γ : Ext Fq) :
    KP F ν T { s with procs := s.procs.set n { x with batch := some (sid, M), own := some k }
                      log := .read (.challenge a) γ :: .datum (.dealt sid (num x.job.com x.party) k.digests) a ::
                        .datum (.list x.job M obj x.named) sid :: s.log } := by
  intro hF hB
  set x' : Proc κ := { x with batch := some (sid, M), own := some k } with ex
  set s' : State κ := { s with procs := s.procs.set n x'
                               log := .read (.challenge a) γ :: .datum (.dealt sid (num x.job.com x.party) k.digests) a ::
                                 .datum (.list x.job M obj x.named) sid :: s.log } with es
  have hp : s'.procs = s.procs.set n x' := rfl
  have suf : s.log <:+ s'.log := ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
  have hl' : ∀ e ∈ s.log, e ∈ s'.log := fun _ h => suf.subset h
  have hB0 := bound_of_suffix suf hB
  have I0 := hI hB0
  obtain ⟨-, hsn, hsa, -⟩ := (I0.honest n x hx).2.2.2.2 hc.1
  have hg : x.Grows x' := Proc.Grows.join hc.1 rfl rfl rfl rfl rfl rfl rfl
  have nu (e) (he : e ∈ s'.log) (hn : e ∉ s.log) (hu : Universal e) : e = .datum (.list x.job M obj x.named) sid := by
    simp only [es, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | h
    exacts [hu.elim, hu.elim, rfl, absurd h hn]
  have pok' : POK s' x' := by
    refine ⟨I0.sound x (List.mem_of_getElem? hx), fun sid' M' hb' => ?_, fun b hb' => ?_, fun b hb' V hV => ?_, fun W hW rest r hr => ?_,
      fun y rest hy => ?_⟩
    · cases hb'
      exact ⟨obj, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), k, rfl, a, γ,
        List.mem_cons_of_mem _ List.mem_cons_self, List.mem_cons_self⟩
    · cases hb'; exact hc.2.1
    · cases hsn.symm.trans hV
    · cases hsn.symm.trans hW
    · rw [show x'.said = [] from hsa] at hy; cases hy
  have st := stable_set hν I0 hB hl' hx hp hg (fun sid' M' e => (pok'.joined sid' M' e).imp fun _ h => ⟨_, h.1⟩) pok'.listed
  have grow := carried_set hx hp hg fun _ h => h
  obtain ⟨hon, pok⟩ := procs_set I0 hl' st hx hp hg rfl (e := []) (by simp [es]) pok'
  have aux' : AuxOK F s' := (hA hB0).next F grow fun _ _ _ _ _ _ _ hm hold => by cases nu _ hm hold trivial
  refine ⟨inv_later F I0 hB hF hl' grow st hon pok (e := []) (by simp [es]) (f := []) rfl (gl := []) (by simp [es]) (dl := []) rfl
    (fun _ _ _ _ _ hm hold => ?_) (fun _ _ _ _ _ _ _ hm hold => by cases nu _ hm hold trivial)
    aux' (fun _ _ _ _ _ hm hold => by cases nu _ hm hold trivial) (by simp) (by simp) (by simp) (by simp), aux'⟩
  cases nu _ hm hold trivial
  refine ⟨⟨x', mem_new hx hp, rfl, rfl, hc.2.1⟩, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.1, fun i hi m hm' => ?_, hc.2.2.2.2.2.2.1⟩
  obtain ⟨y, hy, y1, y2, y3⟩ := hc.2.2.2.2.2.1 i hi m hm'
  obtain ⟨y', hy', g, -⟩ := grow y hy
  exact ⟨y', hy', g.1.trans y1, g.2.1.trans y2, g.2.2.2.1.trans y3⟩

theorem member_snoc (s : State κ) (y : Proc κ) (hy : y.batch = none) (sid : κ.Digest) (i : Party p) :
    ({ s with procs := s.procs ++ [y] } : State κ).member sid i = s.member sid i := by
  unfold State.member
  simp only [List.zipIdx_append, List.find?_append]
  cases h : List.find? _ s.procs.zipIdx with
  | some z => rfl
  | none => simp [hy]

/-- A start. -/
theorem kept_start {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) {y : Proc κ}
    (h1 : Honest ν s s.procs.length y) (h2 : Seated y) (h4 : y.batch = none) : KP F ν T { s with procs := s.procs ++ [y] } := by
  intro hF hB
  have I0 := hI hB
  obtain ⟨-, h6, h7, -⟩ := h1.2.2.2.2 h4
  have st : MemberStable s { s with procs := s.procs ++ [y] } := fun sid i w hw => ⟨w, by rw [member_snoc s y h4]; exact hw, rfl, rfl⟩
  have grow : Carried s { s with procs := s.procs ++ [y] } := fun z hz => ⟨z, List.mem_append_left _ hz, .refl z, fun _ h => h⟩
  have aux' : AuxOK F { s with procs := s.procs ++ [y] } := (hA hB).next F grow fun _ _ _ _ _ _ _ hm hold => absurd hm hold
  refine ⟨inv_later F I0 hB hF (fun _ h => h) grow st (fun m z hz => ?_) (fun z hz => ?_) (e := []) (by simp) (f := []) rfl (gl := []) (by simp)
    (dl := []) rfl (fun _ _ _ _ _ hm hold => absurd hm hold) (fun _ _ _ _ _ _ _ hm hold => absurd hm hold) aux'
    (fun _ _ _ _ _ hm hold => absurd hm hold) (by simp) (by simp) (by simp) (by simp), aux'⟩
  · rw [List.getElem?_append] at hz
    split at hz
    · exact I0.honest m z hz
    · simp only [List.getElem?_singleton] at hz; split at hz
      · cases hz; obtain rfl : m = s.procs.length := by omega
        exact h1
      · cases hz
  · rcases List.mem_append.1 hz with hz | hz
    · exact (I0.pok hz).mono (fun _ h => h) st
    · rw [List.mem_singleton.1 hz]
      exact ⟨h2, fun sid M hb => (by rw [h4] at hb; cases hb), fun b hb => (by rw [h4] at hb; cases hb), fun b hb => (by rw [h4] at hb; cases hb),
        fun W hW => (by rw [h6] at hW; cases hW), fun c rest hc => (by rw [h7] at hc; cases hc)⟩

/-- What the checks of a newcomer show. -/
theorem welcome_spec {s : State κ} {j job sid V J c old} (h : s.welcome j job sid V J = some (c, old)) :
    j ∉ p.C ∧ j ∈ (κ.next c).members ∧ ∃ a, job = .reshare c a ∧ ∃ x ∈ s.procs, x.job = job ∧ x.batch.map (·.1) = some sid ∧ x.line = some old ∧
      (x.party ∈ p.C ∨ (s.gift x.party sid V).isSome) ∧ (κ.com c).Fit := by
  unfold State.welcome at h
  split at h
  · split at h
    · rename_i hc
      obtain ⟨_, h, ⟨⟩⟩ := Option.map_eq_some_iff.1 h
      obtain ⟨x, hx, hl⟩ := Option.bind_eq_some_iff.1 h
      have := List.find?_some hx
      simp only [decide_eq_true_eq] at this
      exact ⟨hc.1, hc.2.1, _, rfl, x, List.mem_of_find?_eq_some hx, this.2.1, this.2.2, hl, hc.2.2.2.2 _ this.1, hc.2.2.1⟩
    · cases h
  · cases h
/-- A newcomer stores its share. -/
theorem kept_settle (hν : Function.Injective ν) {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    {j job sid V J c old} (h : s.welcome j job sid V J = some (c, old)) (a : κ.Digest) (v : Vec 5 Fq) :
    KP F ν T { s with disk := s.disk ++ [⟨j, .moved a old c sid V, v⟩], log := .datum (.name sid V old.key.1 old.key.2) a :: s.log } := by
  obtain ⟨h1, h2, b, rfl, x, hx, e1, e2, e3, e4, e5⟩ := welcome_spec h
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hx
  obtain ⟨M, hb⟩ := batch_of e2
  refine kept_gen F T hν hI hA (List.suffix_cons _ _) (fun e he hn _ => (List.mem_cons.1 he).elim
      (fun h => ⟨_, _, _, _, _, h, _, List.mem_append_right _ List.mem_cons_self, rfl, rfl⟩) fun he => absurd he hn)
    hn hb (set_self hn).symm (.refl x) (fun _ h => h) (e := [_]) rfl (.inl rfl) (gl := []) (List.append_nil _).symm rfl id
    (fun I0 _ _ k hk => ?_) fun _ _ _ h => by cases h
  rw [List.mem_singleton.1 hk]
  obtain ⟨o1, -, o3, -⟩ := I0.honest n x hn
  rw [e1, e3] at o3
  obtain ⟨k', hk', e⟩ := Option.map_eq_some_iff.1 o3.symm
  have := List.find?_some hk'
  simp only [decide_eq_true_eq] at this
  exact ⟨h1, h2, List.mem_cons_self, x, hx, by rw [e1, ← e, this.2], e3, e2, e4.resolve_left o1, e5⟩

theorem drive_kept {Q σ : Type} {R : Q → Type} (hν : Function.Injective ν) (hook : Hook κ Q R σ) (ω : Draws κ) (hω : ω.2 = ν)
    (mv : Move κ) (s : State κ) (z : σ) (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) :
    Leaves (fun r => KP F ν T { r.1.2.1 with log := r.2 }) ((drive F Γ H E hook ω mv s z).serve (resolve F) s.log) := by
  subst hω
  unfold drive
  split
  · refine lv_pure ?_
    dsimp only
    split_ifs with hc hlen
    · refine kept_start F T hI hA ⟨hc.1, ⟨hlen, rfl⟩, rfl, hc.2.2.2.2.2.2.2, fun _ => ⟨rfl, rfl, rfl, rfl⟩⟩
        ⟨hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.2.1, fun c a hj => ?_⟩ rfl
      have := hc.2.2.2.2.2.1; dsimp only at hj; subst hj; exact this
    · exact absurd hc.2.1 hlen
    · exact kp_self F T hI hA
  · split
    · rename_i hw
      split
      · simp only [settle, Common.serve_map, hash, Common.serve_call, resolve, Function.comp_def, Functor.map_map]
        exact lv_map fun a => kept_settle F T hν hI hA hw a _
      · exact lv_pure (kp_self F T hI hA)
    · exact lv_pure (kp_self F T hI hA)
  · rename_i n M obj d x hx
    dsimp only
    split
    · rename_i hc
      repeat' (first | (simp only [Common.serve_seq, Common.serve_map, Common.serve_pure, Common.serve_call, hash, look, resolve, pure_bind, bind_pure_comp, Functor.map_map, map_pure, bind_map_left, Function.comp_def]) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | dsimp only)
      exact kept_deal F T hν hI hA hx ⟨d, _⟩ hc _ _ _
    · exact lv_pure (kp_self F T hI hA)
  · rename_i x _ _ _ hx
    cases hb : x.batch with
    | none => exact lv_pure (kp_self F T hI hA)
    | some b => exact step_kept F Γ H E T hν hook ω.1 _ x b.1 b.2 _ s z hx (by rw [hb]) hI hA
  · exact lv_pure (kp_self F T hI hA)

/-- The log of honest code fits the table. -/
theorem det_fits {Q β : Type} {R : Q → Type} (c : Act κ Q R β) (l : List (Entry κ)) (hl : ∀ e ∈ l, Entry.Fits F T e) :
    Leaves (fun r => ∀ e ∈ r.2, Entry.Fits F T e) (c.serve (det F T) l) := by
  refine lv_serve_inv (I := fun l => ∀ e ∈ l, Entry.Fits F T e) (det F T) (fun x l h => ?_) c hl
  rcases x with a | a | a
  · exact lv_map fun _ => h
  · exact List.forall_mem_cons.2 ⟨rfl, h⟩
  · refine lv_pure ?_
    dsimp only; split
    · exact h
    · exact List.forall_mem_cons.2 ⟨rfl, h⟩

theorem hostL_form {Q σ : Type} {R : Q → Type} (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ) (s : State κ × σ) :
    hostL F Γ H E T hook ω x s = (answer F Γ H E hook ω x s).via (tbl T) := by
  unfold hostL; congr 1

theorem keeps_first {Q σ : Type} {R : Q → Type} (hF : ∀ a, NoDraw (F.code a)) (hook : Hook κ Q R σ) (ω : Draws κ) (x : In κ ⊕ Move κ)
    (s : State κ × σ) (hν : Function.Injective ω.2) (hK : Kept F T ω.2 s.1) :
    Leaves (fun y => Kept F T ω.2 y.2.1 ∧ s.1.log <:+ y.2.1.log) (hostL F Γ H E T hook ω x s) := by
  rw [hostL_form]
  refine lv_and ?_ (lv_mono (lv_via (answer_extends F Γ H E hook ω x s) _) fun _ h => h.1)
  rcases x with x | mv
  · refine lv_via ?_ _
    rcases x with _ | _ | _ | _ | ⟨_ | _, sid, d, u, i, l⟩
    iterate 4 exact lv_map fun _ => hK
    · show Leaves _ (if (i, sid) ∈ s.1.disclosed ∨ (l, sid) ∈ s.1.disclosed then _ else _)
      split
      · exact lv_map fun _ => hK
      · exact lv_pure hK
    · exact lv_map fun _ => hK
  · have e : answer F Γ H E hook ω (.inr mv) s = (fun (y, l) => ((y.1, (y.2.1.procs[mv.proc s.1]?).map fun x =>
        (x.toFace, kind (place Γ H E y.2.1 x).1, (place Γ H E y.2.1 x).2)), { y.2.1 with log := l }, y.2.2)) <$>
        (drive F Γ H E hook ω mv s.1 s.2).serve (resolve F) s.1.log := rfl
    rw [e, via_map]
    have a := lv_via (drive_kept F Γ H E T hν hook ω rfl mv s.1 s.2 hK.2.2 hK.2.1) (tbl T)
    have b : Leaves (fun r => ∀ e ∈ r.2, Entry.Fits F T e)
        (((drive F Γ H E hook ω mv s.1 s.2).serve (resolve F) s.1.log).via (tbl T)) := by
      rw [serve_det F T hF]; exact det_fits F T _ _ hK.1
    exact lv_map' (lv_and a b) fun r ⟨h₁, h₂⟩ => ⟨h₂, fun hB => (h₁ h₂ hB).2, fun hB => (h₁ h₂ hB).1⟩

theorem keeps : Keeps := fun _ _ F Γ _ H E _ _ _ hF =>
  ⟨fun T hook ω x s hν hK => keeps_first F Γ H E T hF hook ω x s hν hK, fun T hook ω x s ρ => keeps_L F Γ H E T hook ω x s ρ,
    fun ρ g hook ω x s => keeps_E F Γ H E ρ g hook ω x s⟩
end Gyre.Records.Late
