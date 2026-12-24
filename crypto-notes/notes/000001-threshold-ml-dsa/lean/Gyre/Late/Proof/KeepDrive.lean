import Gyre.Late.Proof.KeepStep
/-! # Starts and deals keep the invariant, and so does every move -/
noncomputable section
namespace Gyre.Late
open Common Gyre.Circuit Gyre.Engine Classical Finset Prog
variable {p : Setup} {κ : Kinds p} {Q σ α : Type} {R : Q → Type} (F : Format κ) (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)
variable {ν : Fin p.procs → κ.Digest} (T : (x : In κ) → x.Out)

/-- A deal. -/
theorem kept_deal (hν : Function.Injective ν) {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s)
    {n : ℕ} {x : Proc κ} (hx : s.procs[n]? = some x) {M : Hellos κ} {obj : Finset (Party p × Party p)}
    (hc : x.batch = none ∧ M x.party = some x.hello ∧ p.T ≤ #{i | (M i).isSome} ∧ #{i | (M i).isSome} ≤ p.T + p.f ∧
      (∀ i ∉ p.C, ∀ m ∈ M i, ∃ y ∈ s.procs, y.party = i ∧ y.job = x.job ∧ y.hello = m) ∧
      ∀ a ∈ obj, (M a.1).isSome ∧ (M a.2).isSome ∧ (a.1 ∈ p.C ∨ a.2 ∈ p.C))
    (sid a : κ.Digest) (γ : Ext Fq) (k : Head κ) {x' : Proc κ}
    (e1 : x'.party = x.party) (e2 : x'.job = x.job) (e3 : x'.hello = x.hello) (e4 : x'.batch = some (sid, M)) (e5 : x'.own = some k)
    (e6 : x'.said = x.said) (e7 : x'.seen = x.seen) (e8 : x'.points = x.points) (e9 : x'.pads = x.pads)
    {s' : State κ} (hp : s'.procs = s.procs.set n x')
    (hlog : s'.log = .read (.challenge a) γ :: .datum (.dealt sid x.party k.digests) a :: .datum (.list x.job M obj (s.named x)) sid :: s.log)
    (hd : s'.disk = s.disk) (hf : s'.first = s.first) (hdi : s'.disclosed = s.disclosed) : KP F ν T s' := by
  intro hF hB
  have hl' : s.log <:+ s'.log := by rw [hlog]; exact ((List.suffix_cons _ _).trans (List.suffix_cons _ _)).trans (List.suffix_cons _ _)
  have hB0 := bound_of_suffix hl' hB
  have I0 := hI hB0
  obtain ⟨-, -, -, hnone⟩ := I0.honest n x hx
  obtain ⟨-, hsn, hsa, -⟩ := hnone hc.1
  have hg : x.Grows x' := Proc.Grows.join hc.1 e1 e2 e3 e7 e8 e9
  have hmem (e) (he : e ∈ s'.log) : e ∈ s.log ∨ e = .read (.challenge a) γ ∨ e = .datum (.dealt sid x.party k.digests) a ∨
      e = .datum (.list x.job M obj (s.named x)) sid := by
    rw [hlog] at he; simp only [List.mem_cons] at he; rcases he with h | h | h | h <;> simp_all
  have mem_new : x' ∈ s'.procs := List.mem_of_getElem? (by rw [hp, get_set hx n, if_pos rfl])
  have grow (y : Proc κ) (hy : y ∈ s.procs) : ∃ y' ∈ s'.procs, y.Grows y' ∧ y'.job = y.job ∧ y'.party = y.party ∧ y'.hello = y.hello := by
    obtain ⟨m, hm⟩ := List.mem_iff_getElem?.1 hy
    by_cases e : m = n
    · subst e; rw [hx] at hm; cases hm; exact ⟨x', mem_new, hg, e2, e1, e3⟩
    · exact ⟨y, List.mem_of_getElem? (by rw [hp, get_set hx m, if_neg e]; exact hm), .refl y, rfl, rfl, rfl⟩
  have en : s'.named x' = s.named x := by simp only [State.named, State.key, State.stored, hd, e1, e2]
  have pok' : POK s' x' := by
    refine ⟨fun sid' M' hb' => ?_, fun b hb' => ?_, fun b hb' V hV => ?_, fun W hW rest r hr => ?_, fun y rest hy => ?_⟩
    · rw [e4] at hb'; cases hb'
      refine ⟨obj, by rw [en, e2, hlog]; simp, k, e5, a, γ, by rw [e1, hlog]; simp, by rw [hlog]; simp⟩
    · rw [e4] at hb'; cases hb'; rw [e1, e3]; exact hc.2.1
    · rw [e7, hsn] at hV; cases hV
    · rw [e7, hsn] at hW; cases hW
    · rw [e6, hsa] at hy; cases hy
  have aux' : AuxOK F s' := by
    intro sid' D' h' u' dd hm
    rcases hmem _ hm with hold | h | h | h
    · obtain ⟨y, hy, b, e'⟩ := hA hB0 sid' D' h' u' dd hold
      obtain ⟨y', hy', g, gj, gp, -⟩ := grow y hy
      obtain ⟨M', eb⟩ := batch_of b
      refine ⟨y', hy', by rw [(g.2.2.2.1 _ eb).1]; rfl, ?_⟩
      rw [e', named_disk hd]; simp only [State.named, State.key, gj, gp]
    all_goals simp at h
  refine ⟨inv_set F hν I0 hB hF hl' hx hp hg (e := []) (by simp [hd]) (f := []) (by simp [hf]) (dl := []) (by simp [hdi])
    ⟨?_, ?_, ?_, fun e => by rw [e4] at e; cases e⟩ pok' (fun job' M' obj' key' sid' hm hold => ?_)
    (fun _ _ _ _ _ hm hold => by rcases hmem _ hm with h | h | h | h; exacts [absurd h hold, by simp at h, by simp at h, by simp at h])
    aux' (fun _ _ _ _ _ hm hold => by rcases hmem _ hm with h | h | h | h; exacts [absurd h hold, by simp at h, by simp at h, by simp at h])
    (by simp) (by simp) (by simp), aux'⟩
  · rw [e1]; exact (I0.honest n x hx).1
  · rw [e3]; exact (I0.honest n x hx).2.1
  · intro c' a' w B hj; rw [e1]
    obtain ⟨k', hk'⟩ := Option.isSome_iff_exists.1 ((I0.honest n x hx).2.2.1 c' a' w B (e2 ▸ hj))
    simp only [State.stored, hd] at hk' ⊢; rw [hk']; rfl
  · rcases hmem _ hm with h | h | h | h
    · exact absurd h hold
    · simp at h
    · simp at h
    · simp only [Entry.datum.injEq, Datum.list.injEq] at h
      obtain ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩ := h
      refine ⟨⟨x', mem_new, e2, e4, by rw [e1, e3]; exact hc.2.1⟩, hc.2.2.1, hc.2.2.2.1, fun i hi m hm' => ?_, hc.2.2.2.2.2⟩
      obtain ⟨y, hy, y1, y2, y3⟩ := hc.2.2.2.2.1 i hi m hm'
      obtain ⟨y', hy', -, gj, gp, gh⟩ := grow y hy
      exact ⟨y', hy', gp.trans y1, gj.trans y2, gh.trans y3⟩

theorem member_snoc (s : State κ) (y : Proc κ) (hy : y.batch = none) (sid : κ.Digest) (i : Party p) :
    ({ s with procs := s.procs ++ [y] } : State κ).member sid i = s.member sid i := by
  unfold State.member
  simp only [List.zipIdx_append, List.find?_append]
  cases h : List.find? _ s.procs.zipIdx with
  | some z => rfl
  | none => simp [hy]

/-- A start. -/
theorem kept_start {s : State κ} (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) {y : Proc κ}
    (h1 : y.party ∉ p.C) (h2 : ∃ h : s.procs.length < p.procs, y.hello.1 = ν ⟨s.procs.length, h⟩)
    (h3 : ∀ c a w B, y.job = .sign c a w B → (s.stored y.party a).isSome) (h4 : y.batch = none) (h5 : y.own = none)
    (h6 : y.seen = none) (h7 : y.said = []) (h8 : y.halted = false) :
    KP F ν T { s with procs := s.procs ++ [y] } := by
  intro hF hB
  have I0 := hI hB
  have A0 := hA hB
  have mem (z : Proc κ) (hz : z ∈ s.procs ++ [y]) : z ∈ s.procs ∨ z = y := by simpa using hz
  have get (m : ℕ) (z : Proc κ) (hz : (s.procs ++ [y])[m]? = some z) : s.procs[m]? = some z ∨ (m = s.procs.length ∧ z = y) := by
    rw [List.getElem?_append] at hz
    split at hz
    · exact .inl hz
    · right; simp only [List.getElem?_singleton] at hz; split at hz
      · rename_i hlt hz0; cases hz; exact ⟨by omega, rfl⟩
      · cases hz
  have mb := member_snoc s y h4
  have pok_y : POK { s with procs := s.procs ++ [y] } y :=
    ⟨fun sid M hb => (by rw [h4] at hb; cases hb), fun b hb => (by rw [h4] at hb; cases hb), fun b hb => (by rw [h4] at hb; cases hb),
      fun W hW => (by rw [h6] at hW; cases hW), fun c rest hc => (by rw [h7] at hc; cases hc)⟩
  have pok (z : Proc κ) (hz : z ∈ s.procs ++ [y]) : POK { s with procs := s.procs ++ [y] } z := by
    rcases mem z hz with hz | rfl
    · exact (I0.pok hz).mono (fun _ h => h) rfl fun sid i w hw => ⟨w, by rw [mb]; exact hw, rfl⟩
    · exact pok_y
  refine ⟨⟨I0.data, I0.reads, fun m z hz => ?_, fun z hz => (pok z hz).joined, fun job M obj key sid hl => ?_,
    fun z hz => (pok z hz).listed, fun z hz => (pok z hz).tested, fun sid D h u d hd => ?_, I0.aux, fun z hz => (pok z hz).coins,
    fun z hz => (pok z hz).said, fun k hk => ?_, I0.names, fun job sid V k hk => ?_, fun j sid hj => by rw [mb]; exact I0.disclosed j sid hj⟩,
    fun sid D h u d hd => ?_⟩
  · rcases get m z hz with hz | ⟨rfl, rfl⟩
    · exact I0.honest m z hz
    · exact ⟨h1, h2, h3, fun _ => ⟨h5, h6, h7, h8⟩⟩
  · obtain ⟨⟨z, hz, a, b, c⟩, d₁, d₂, d₃, d₄⟩ := I0.lists job M obj key sid hl
    refine ⟨⟨z, by simp [hz], a, b, c⟩, d₁, d₂, fun i hi m hm => ?_, d₄⟩
    obtain ⟨w, hw, w1, w2, w3⟩ := d₃ i hi m hm
    exact ⟨w, by simp [hw], w1, w2, w3⟩
  · obtain ⟨z, hz, a, V, hV, b, c⟩ := I0.firsts sid D h u d hd
    exact ⟨z, by simp [hz], a, V, hV, b, c⟩
  · obtain ⟨z, hz, a, b, c, W, hW, rest, V, r1, r2, r3⟩ := I0.disk k hk
    exact ⟨z, by simp [hz], a, b, c, W, hW, rest, V, r1, r2, r3⟩
  · obtain ⟨z, hz, a, b, W, hW, rest, r1, r2⟩ := I0.first job sid V k hk
    exact ⟨z, by simp [hz], a, b, W, hW, rest, r1, r2⟩
  · obtain ⟨z, hz, a, b⟩ := A0 sid D h u d hd
    exact ⟨z, by simp [hz], a, b⟩

theorem drive_kept {Q σ : Type} {R : Q → Type} (hν : Function.Injective ν) (hook : Hook κ Q R σ) (ω : Draws κ) (hω : ω.2 = ν)
    (mv : Move κ) (s : State κ) (z : σ) (hI : Bound s.log → Inv ν s) (hA : Bound s.log → AuxOK F s) :
    Leaves (fun r => KP F ν T { r.1.2.1 with log := r.2 }) ((drive F Γ H E hook ω mv s z).serve (resolve F) s.log) := by
  subst hω
  unfold drive
  split
  · refine lv_pure ?_
    dsimp only
    split_ifs with hc hlen
    · refine kept_start F T hI hA hc.1 ⟨hlen, rfl⟩ (fun c a w B hj => ?_) rfl rfl rfl rfl rfl
      have := hc.2.2; dsimp only at hj; subst hj; exact this
    · exact absurd hc.2.1 hlen
    · exact kp_self F T hI hA
  · rename_i n M obj d x hx
    split
    · rename_i hc
      repeat' (first | (simp only [Common.serve_seq, Common.serve_map, Common.serve_pure, Common.serve_call, hash, look, resolve, pure_bind, bind_pure_comp, Functor.map_map, map_pure, bind_map_left, Function.comp_def]) | refine lv_bind (fun _ => ?_) | refine lv_map (fun _ => ?_) | refine lv_pure ?_ | dsimp only)
      rename_i sid a γ
      refine kept_deal F T hν hI hA hx hc sid a γ ⟨d, (κ.coeff (listed M) x.party).symm (header (rows x.job M) (ω.1.of n) γ).sigma⟩
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl ?_ rfl rfl rfl
      all_goals rfl
    · exact lv_pure (kp_self F T hI hA)
  · rename_i x _ _ hx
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
end Gyre.Late
