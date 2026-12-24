import Refine.Gyre.Proof.LeadKeeps
import Refine.Gyre.Proof.Early
/-! # Signatures in place of tags, the dealings and the start keep the form of the specification's coordinator -/
noncomputable section
namespace Refine.Gyre
open Common Classical
open _root_.Gyre _root_.Gyre.Party
variable {O : Oracles} {d : Lead} {S A L : Prop}

theorem noted_fold {α : Type} (f : Lead → α → Lead) (h : ∀ c x, Noted c (f c x) ∧ (f c x).lacking = c.lacking) (l : List α) (d : Lead) :
    Noted d (l.foldl f d) ∧ (l.foldl f d).lacking = d.lacking := by
  induction l generalizing d with
  | nil => exact ⟨.refl d, rfl⟩
  | cons x l ih => exact ⟨(h d x).1.trans (ih _).1, (ih _).2.trans (h d x).2⟩
theorem Tidy.noted {d' : Lead} (h : Tidy O d S A L) (n : Noted d d') (e : d'.lacking = d.lacking) (hm : d.mode ≠ .over → d.mode ≠ .dealing) :
    Tidy O d' S A L := by
  have l := n.length
  have md : d'.mode = d.mode := by rw [n.rest]
  refine ⟨h.toFirm.noted n (e ▸ h.lacking), fun m => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h.live (md ▸ m)
  refine ⟨by rw [n.rest]; exact h1, h2.noted n, by rw [l, n.rest]; exact h3, ⟨fun c => absurd (md ▸ c) (hm (md ▸ m)),
    (stage_noted n h4).2⟩, by rw [n.rest]; exact h5, by rw [l, n.rest]; exact h6, l ▸ h7, ?_⟩
  rw [l, e, n.rest]; exact h8
theorem Tidy.attested (h : Tidy O d S A L) (hm : d.mode ≠ .over) (hs : d.side = .attest) (r) : Tidy O (d.attested O r).2 S A L := by
  have hd : d.mode ≠ .dealing := fun c => by have := ((h.live hm).2.2.2.1.1 c).2; rw [hs] at this; cases this
  unfold Lead.attested
  extract_lets good l c g mend
  obtain ⟨n, e⟩ : Noted d c ∧ c.lacking = d.lacking := noted_fold _ (fun c x => by
    split_ifs
    exacts [⟨.refl _, rfl⟩, ⟨noted_leave .., rfl⟩, ⟨noted_name .., rfl⟩, ⟨noted_hush .., rfl⟩]) l d
  have t := h.noted n e fun _ => hd
  have md : c.mode = d.mode := by rw [n.rest]
  have sd : c.side = .attest := by rw [n.rest]; exact hs
  split
  · exact t.toFirm.fail
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := t.live (md ▸ hm)
  obtain ⟨b1, b2, b3, b4, b5⟩ := h8 (by rw [sd]; nofun)
  have ll : (c.log.modify c.vouched.1 fun e => { e with own := e.own.mapIdx mend }).length = c.log.length := List.length_modify ..
  refine ⟨{ t.toFirm with log := fun e he => ?_, start := ?_ }, fun _ => ⟨h1, ?_, ll ▸ h3, ⟨fun q => absurd (md ▸ q) hd,
    fun q => ⟨ll ▸ (h4.2 q).1, (h4.2 q).2⟩⟩, h5, ll ▸ h6, ll ▸ h7, fun _ => ⟨b1, b2, ll ▸ b3, b4, b5⟩⟩⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    rw [List.getElem?_modify] at hk
    obtain ⟨e', h1, rfl⟩ := Option.map_eq_some_iff.1 hk
    have := t.log e' (List.mem_of_getElem? h1)
    split
    · exact ⟨this.1, this.2.1.imp (fun q => by simp [q]) fun q => by simpa using q, this.2.2⟩
    · exact this
  · obtain ⟨e, he, h'⟩ := t.start
    exact ⟨e, by rw [Option.mem_def, List.getElem?_modify_ne _ _ b4]; exact he, h'⟩
  · obtain ⟨e, he, q1, q2⟩ := h2.resolve_left b4
    refine .inr ⟨{ e with own := e.own.mapIdx mend }, by rw [Option.mem_def, List.getElem?_modify_eq, he]; rfl, by simpa using q1, fun b hb => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 hb
    have := q2 _ (List.getElem_mem hk)
    simp only [mend]
    split
    · simp only [List.length_append, List.length_take]; omega
    · exact this
/-- The state in which the test goes out. -/
def dealers (O : Oracles) (d : Lead) (a : Party.Answers) : Lead :=
  let g : Party.Answers := a.filter fun x => d.Dealt O x.1 x.2
  let c : Lead := d.name ((a.filter fun x => ¬ d.Dealt O x.1 x.2).map (·.1))
  { c with
    members := g.map (·.1), headers := g.map (cut ·.2 1 c.batch.headerLen)
    seals := g.map fun x => c.batch.listed.flatMap fun l => if l = x.1 then zeros sealBytes else (c.parcel x.1 x.2 l).take sealBytes
    view := c.task.firstView O E c.batch g.length (putParties (g.map (·.1)) ++ g.flatMap fun x => cut x.2 1 (c.batch.headerLen + sigBytes)) }
theorem Sorted.dealers {a} (h : Sorted O d a S A L) (hm : d.mode = .dealing) (hT : d.task.who.T ≤ (dealers O d a).members.length) :
    Firm O (dealers O d a) := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := h.stage.1 hm
  have sub : (Refine.Gyre.dealers O d a).members.Sublist (a.map (·.1)) := List.filter_sublist.map _
  exact { h.toFirm.name _ with
    members := (h.ans.1.sub sub).mono h.members.2, many := hT
    log := fun e he => by
      obtain ⟨e0, q, -, q'⟩ := h.start
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
      have : k = 0 := by have := (List.getElem?_eq_some_iff.1 hk).1; change k < d.log.length at this; omega
      subst this
      obtain rfl : e = e0 := Option.some.inj (hk.symm.trans q)
      exact ⟨(h.log e he).1, .inl q', (h.log e he).2.2⟩
    objections := by rw [show (Refine.Gyre.dealers O d a).objections = [] from h.none (by omega)]; simp
    active := by rw [show (Refine.Gyre.dealers O d a).request.active = [] from w6]; exact among_nil _
    blocks := by rw [show (Refine.Gyre.dealers O d a).request.blocks = [] from w7]; exact among_nil _
    lacking := by rw [show (Refine.Gyre.dealers O d a).lacking = [] from h.dealing hm]; exact among_nil _
    gifts := by rw [show (Refine.Gyre.dealers O d a).gifts = [] from h.noGifts]; exact ⟨among_nil _, nofun⟩ }
theorem Sorted.dealt {a} (h : Sorted O d a S A L) (hm : d.mode = .dealing) (hT : d.task.who.T ≤ (Refine.Gyre.dealers O d a).members.length)
    {P : Engine.Plan Fq} (hP : ∀ v k, P = .sum v k → v.length ≤ 2 ^ 23) {common own} (hc : common ≠ [])
    (ho : own.length = (Refine.Gyre.dealers O d a).members.length) {S' : Prop} :
    Tidy O (((Refine.Gyre.dealers O d a).round P).send common own .running).2 S' False False := by
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := h.stage.1 hm
  have o0 := h.none (by omega)
  have f := (h.dealers hm hT).round hP
  have hl : (((Refine.Gyre.dealers O d a).round P).send common own .running).2.log.length = 2 := by
    show (d.log ++ [_]).length = 2; rw [List.length_append, w1]; rfl
  refine ⟨f.send _ hc (.inr ho), fun _ => ⟨h.noGifts, .inl w5, fun _ => o0, ⟨nofun, fun _ => ⟨hl.ge, ?_, ?_, fun s hs => ?_⟩⟩, fun _ => nofun,
    nofun, nofun, fun e => absurd h.side e⟩⟩
  · exact (List.length_map _).trans (List.length_map _).symm
  · exact (List.length_map _).trans (List.length_map _).symm
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hs
    have D : d.Dealt O x.1 x.2 := of_decide_eq_true (List.mem_filter.1 hx).2
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => sealBytes) fun l hl => ?_]
    · simp; rfl
    · split
      · simp [zeros]
      · rename_i ne
        have := (D.2.2.2 l hl ne).2.2.1
        show ((d.parcel x.1 x.2 l).take _).length = _
        rw [List.length_take, this, Batch.parcelLen, if_neg (Ne.symm ne)]
        split <;> simp only [sealBytes, parcelHead] <;> omega
end Refine.Gyre
