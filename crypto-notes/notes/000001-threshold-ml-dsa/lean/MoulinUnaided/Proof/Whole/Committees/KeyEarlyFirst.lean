import MoulinUnaided.Proof.Whole.Channels.KeyEarlyNotes
import MoulinUnaided.Proof.Whole.Committees.KeyEarlyEcho
import MoulinUnaided.Proof.Whole.Committees.KeyEarlyNotes
open _root_.Common Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {H : Bytes → Out} {K : Kem} {f : Prf G T}
  {sk : Host N → Bytes} {tab : Slot N → Bytes} {text seals : Bool} {u : Notes N T} {z z' : B.sight.St}
  {v : Vault N T} {F : Table N T} {a : Aim G T}

def Ringed (B : Net G T I₀ R₀) (u : Notes N T) (v : Vault N T) (t : Moulin.Engine.Task G) (j i : Party G) (h : ℕ) : Prop :=
  (Keyed t j i → i ∉ G.C → ∃ k, v.key h = .inr k ∧ whose k = (min i j, max i j)) ∧
  (¬ Keyed t j i → h = (B.record t).elim 0 fun no => u.key (.inr no) j i)
theorem Inv.first (h : Inv g text u z v F) (hA : g.Aimed z a) {rid label n d y} (hs : a.step = .first rid label)
    (hw : g.Went z (some a) (.echo n d y) z') {ring : Party G → ℕ} (hr : ∀ i, Ringed B u v a.task a.seat i (ring i)) :
    Inv g text { u.keep (.inl rid) (Function.update (fun _ => none) a.seat (some ring)) with
      rid := Function.update u.rid a.run (some rid) } z' v F := by
  obtain ⟨-, hn, hn', hnew⟩ := hw.first a rfl rid label hs n d y rfl
  have hb := hA.born (by rw [hs]; nofun)
  have born := hw.born_eq nofun
  have met := hw.met_eq fun b hb d y e => by cases hb; rw [hs] at e; cases e
  have passed := hw.passed_eq nofun
  have stored := hw.stored_eq nofun
  have rid' {c} (hc : c ≠ a.run) : g.rid z' c = g.rid z c := (hw.rid c).elim id fun ⟨b, hb, e, _⟩ => by cases hb; exact (hc e).elim
  have up {c j t r} (hc : g.Is z c j t r) : g.Is z' c j t r := by
    have e : c ≠ a.run := by rintro rfl; rw [hc.2] at hn; cases hn
    exact ⟨born ▸ hc.1, (rid' e).trans hc.2⟩
  have new : g.Is z' a.run a.seat a.task rid := ⟨born ▸ hb, hn'⟩
  have down {c j t r} (hc : g.Is z' c j t r) : g.Is z c j t r ∨ c = a.run ∧ j = a.seat ∧ t = a.task ∧ r = rid := by
    by_cases e : c = a.run
    · subst e
      have h1 := hc.1.symm.trans new.1; have h2 := hc.2.symm.trans new.2
      cases h1; cases h2; exact .inr ⟨rfl, rfl, rfl, rfl⟩
    · exact .inl ⟨born ▸ hc.1, rid' e ▸ hc.2⟩
  have none' : u.rings (.inl rid, a.seat) = none := by
    by_contra e
    obtain ⟨c, t, hc⟩ := (h.ring rid a.seat).1 (Option.isSome_iff_ne_none.2 e)
    exact (hnew c _ t hc.1 hc.2).1 rfl
  generalize hu : ({ u.keep (.inl rid) (Function.update (fun _ => none) a.seat (some ring)) with
      rid := Function.update u.rid a.run (some rid) } : Notes N T) = u'
  have mine : u'.rings (.inl rid, a.seat) = some ring := by rw [← hu]; simp [Notes.keep, none']
  have other {y} (hy : y ≠ (.inl rid, a.seat)) : u'.rings y = u.rings y := by
    rw [← hu]
    obtain ⟨w, j⟩ := y
    by_cases e : w = .inl rid
    · subst e
      have : j ≠ a.seat := by rintro rfl; exact hy rfl
      simp [Notes.keep, this]
    · exact Notes.keep_ne e
  have kept {y} (hy : (u.rings y).isSome) : u'.rings y = u.rings y := other (by rintro rfl; rw [none'] at hy; cases hy)
  have key {c j t r} (hc : g.Is z c j t r) : u'.key (.inl r) j = u.key (.inl r) j :=
    funext (Notes.key_congr (kept ((h.ring r j).2 ⟨c, t, hc⟩)))
  have right (no j) : u'.rings (.inr no, j) = u.rings (.inr no, j) := other nofun
  have rkey (no) : u'.key (.inr no) = u.key (.inr no) := funext₂ fun j => Notes.key_congr (right no j)
  have ringed (i) : u'.key (.inl rid) a.seat i = ring i := by simp only [Notes.key, mine, Option.elim]
  have e1 : u'.own = u.own := hu ▸ rfl
  have e2 : u'.host = u.host := hu ▸ rfl
  obtain ⟨hok, hcrew, -, -, hrec⟩ := h.own _ _ _ hb
  refine { h with
    good := hw.good, own := by simpa only [born, e1, right] using h.own, records := by simpa only [right, rkey] using h.records
    pads := passed ▸ h.pads, waves := stored ▸ h.waves, rid := ?_, ring := fun r j => ⟨fun hj => ?_, fun ⟨c, t, hc⟩ => ?_⟩
    once := fun c j t c' j' t' r hc hc' => ?_, named := fun c j t r hc i hi => ?_, taken := fun c j t r hc no hno i hi hj => ?_
    met := fun c j t r hc hm i hi => ?_, unmet := fun c hc hm => ?_, unborn := fun c hc => ?_, sent := fun k e he => ?_
    passed := fun r hp => ?_, seals := fun k r i j hs => ?_
    stored := fun ht n d π hπ => ?_
    host := e2.trans h.host, bound := by simpa only [e1, e2] using h.bound }
  · rw [← hu]; funext c
    by_cases e : c = a.run
    · subst e; exact (Function.update_self ..).trans hn'.symm
    · exact (Function.update_of_ne e ..).trans (h.rid ▸ (rid' e).symm)
  · by_cases e : ((.inl r, j) : (T.Sid ⊕ ℕ) × Party G) = (.inl rid, a.seat)
    · cases e; exact ⟨_, _, new⟩
    · obtain ⟨c, t, hc⟩ := (h.ring r j).1 (other e ▸ hj)
      exact ⟨c, t, up hc⟩
  · obtain hc | ⟨-, rfl, -, rfl⟩ := down hc
    · have := (h.ring r j).2 ⟨c, t, hc⟩
      exact kept this ▸ this
    · rw [mine]; rfl
  · obtain hc | ⟨rfl, rfl, rfl, rfl⟩ := down hc <;> obtain hc' | ⟨rfl, rfl, rfl, e⟩ := down hc'
    · exact h.once _ _ _ _ _ _ _ hc hc'
    · subst e; exact ⟨(hnew _ _ _ hc.1 hc.2).2, fun e => ((hnew _ _ _ hc.1 hc.2).1 e).elim⟩
    · exact ⟨(hnew _ _ _ hc'.1 hc'.2).2.symm, fun e => ((hnew _ _ _ hc'.1 hc'.2).1 e.symm).elim⟩
    · exact ⟨rfl, fun _ => rfl⟩
  · obtain hc | ⟨rfl, rfl, rfl, rfl⟩ := down hc
    · exact key hc ▸ h.named c j t r hc i hi
    rw [ringed]
    by_cases hk : Keyed a.task a.seat i
    · exact (hr i).1 hk (mem_sdiff.1 (mem_of_mem_erase hi)).2
    obtain ⟨h1, -, ⟨no, h3⟩, h4⟩ := unkeyed (B := B) hok hcrew hi hk
    obtain ⟨-, k, h5, -, h6⟩ := h.records no _ (mem_sdiff.1 hcrew).2 (hrec no h3 h1) i h4
    rw [(hr i).2 hk, h3]
    exact ⟨k, h5, by rw [h6, min_comm, max_comm]⟩
  · rw [rkey]
    obtain hc | ⟨rfl, rfl, rfl, rfl⟩ := down hc
    · exact key hc ▸ h.taken c j t r hc no hno i hi hj
    · rw [ringed, (hr i).2 hi, show B.record a.task = some no from hno]; rfl
  · rw [met] at hm
    obtain hc | ⟨rfl, -⟩ := down hc
    · obtain ⟨⟨c', hc'⟩, e⟩ := h.met c j t r hc hm i hi
      exact ⟨⟨c', up hc'⟩, by rw [key hc, key hc']; exact e⟩
    · exact (h.unmet _ hn hm).elim
  · have e : c ≠ a.run := by rintro rfl; rw [hn'] at hc; cases hc
    exact h.unmet c (rid' e ▸ hc) (met ▸ hm)
  · have e : c ≠ a.run := by rintro rfl; rw [new.1] at hc; cases hc
    exact (rid' e).trans (h.unborn c (born ▸ hc))
  · obtain ⟨c, t, r, h1, h2, h3, h4, h5⟩ := h.sent k e he
    exact ⟨c, t, r, up h1, hw.root _ _ h2, key h1 ▸ h3, hw.logged _ _ _ _ h4, met ▸ h5⟩
  · obtain ⟨t, h1, h2⟩ := h.passed r (passed ▸ hp)
    exact ⟨t, h1, fun b hb => (h2 b hb).imp fun _ => up⟩
  · have := h.seals k r i j hs
    exact kept this ▸ this
  · obtain ⟨t, r, h1, hp, h2⟩ := h.stored ht n d π (stored ▸ hπ)
    refine ⟨t, r, hw.root _ _ h1, passed ▸ hp, fun b b' h3 h4 h5 => ?_⟩
    have e : ((.inl r, b) : (T.Sid ⊕ ℕ) × Party G) ≠ (.inl rid, a.seat) := by
      rintro ⟨⟩
      obtain ⟨t', ⟨x, hx⟩, h6⟩ := h.passed _ hp
      obtain ⟨c, hc⟩ := h6 x hx
      obtain rfl := (hnew _ _ _ hc.1 hc.2).2
      obtain ⟨c', hc'⟩ := h6 _ hcrew
      exact (hnew _ _ _ hc'.1 hc'.2).1 rfl
    rw [Notes.key_congr (other e)]
    exact h2 b b' h3 h4 h5
theorem on_ring {label} (ct : Party G → Bytes) (hb : g.born z a.run = some (a.seat, a.task)) {w : Ground B N}
    (h : Inv g text u z w.2.1 w.2.2) : OnGround H K f sk tab seals (family fun i =>
      match (if Keyed a.task a.seat i then u.own a.run i else none) with
      | some (.inl s) => svc (.pair s label (ct i))
      | some (.inr own) => if h : i ∈ G.C then svc (.pairC a.seat ⟨i, h⟩ own label (ct i)) else pure 0
      | none => pure ((B.record a.task).elim 0 fun no => u.key (.inr no) a.seat i)) w fun ring w' =>
      w'.1 = w.1 ∧ Inv g text u z w'.2.1 w'.2.2 ∧ ∀ i, Ringed B u w'.2.1 a.task a.seat i (ring i) := by
  obtain ⟨-, -, h1, h2, -⟩ := h.own _ _ _ hb
  have e0 (i) : (if Keyed a.task a.seat i then u.own a.run i else none) = u.own a.run i := by
    split_ifs with hk
    exacts [rfl, (h1 i hk).symm]
  simp only [e0]
  refine (Ends'.family (I := fun w' => w'.1 = w.1 ∧ Inv g text u z w'.2.1 w'.2.2)
    (P := fun i n w' => Ringed B u w'.2.1 a.task a.seat i n) Grew.refl Grew.trans
    (fun i n s s' hp hr => ⟨fun a b => (hp.1 a b).imp fun k hk => ⟨hr.key hk.1, hk.2⟩, hp.2⟩) (fun i s hs => ?_)
    ⟨rfl, h⟩).mono fun _ _ h => ⟨h.1.1, h.1.2, h.2.2⟩
  have keyed {o} (e : u.own a.run i = some o) : Keyed a.task a.seat i := by_contra fun hk => by rw [h1 i hk] at e; cases e
  split
  · next sl e =>
    refine (on_svc _ s).mono fun r s' hd => ?_
    have hm := hd.2.more
    obtain ⟨hz, ⟨-, hv⟩, hF⟩ := hd
    replace hv := hv (hs.2.host ▸ (h.bound _ _ _ e).1) (hs.2.host ▸ (h.bound _ _ _ e).2)
    have e1 := congrArg Prod.fst hv; have e2 := congrArg Prod.snd hv
    dsimp only at e1 e2
    refine ⟨⟨hz.trans hs.1, by rw [e2, hF]; exact hs.2.add _ _⟩, hm, fun hk hi => ?_, fun hk => (hk (keyed e)).elim⟩
    obtain ⟨sl', e', h3, h4⟩ := h2 i hi hk
    obtain rfl : sl' = sl := by rw [e] at e'; cases e'; rfl
    exact ⟨_, by rw [e1, e2]; exact Vault.add_key .., by rw [← h3, ← h4]; rfl⟩
  · next own e =>
    have out (hi : i ∉ G.C) : False := by
      obtain ⟨sl', e', -⟩ := h2 i hi (keyed e)
      rw [e] at e'; cases e'
    split
    · refine (on_svc _ s).mono fun r s' hd => ?_
      have hm := hd.2.more
      obtain ⟨hz, ⟨k, hv⟩, hF⟩ := hd
      have e2 := congrArg Prod.snd hv
      dsimp only at e2
      exact ⟨⟨hz.trans hs.1, by rw [e2]; exact (hs.2.add _ _).opens hF⟩, hm, fun _ hi => (out hi).elim,
        fun hk => (hk (keyed e)).elim⟩
    · next hi => exact (out hi).elim
  · next e =>
    refine .pure ⟨hs, .refl _, fun hk hi => ?_, fun _ => rfl⟩
    obtain ⟨sl', e', -⟩ := h2 i hi hk
    rw [e] at e'; cases e'
end MoulinUnaided.Whole.Pairwise.OnHosts
