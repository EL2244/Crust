import Flurry.Witness.FullRules
import Flurry.Witness.Join
/-! # The honest coordinator makes a key, in any group -/
noncomputable section
open Common
namespace Flurry.Wit.Full
open Classical Finset Function Setup Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {σ α β : Type}

theorem Wp.among' {M : Type → Type 1} [Monad M] (J : Wp M σ) {D : Finset (Party G)} {a : α} {f : Party G → M α} (v : Party G → α)
    (Inv : Finset (Party G) → σ → Prop)
    (h : ∀ E ⊆ D, ∀ j ∈ D, j ∉ E → #E = place D j → ∀ s, Inv E s → J.W (f j) s fun x t => x = v j ∧ Inv (insert j E) t) {s P}
    (h0 : Inv ∅ s) (hn : ∀ w t, (∀ j ∈ D, w j = v j) → (∀ j ∉ D, w j = a) → Inv D t → P w t) : J.W (Full.among D a f) s P :=
  J.among v Inv h h0 fun t ht => hn _ t (fun _ hj => if_pos hj) (fun _ hj => if_neg hj) ht
section
variable {T : ℕ → β} {D E : Finset (Party G)} {j : Party G} {b : β} {Q : Party G → β → Prop}
/-- The entry of j is new, and the entries of the parties that are done stay. -/
theorem upd_done (hE : E ⊆ D) (hj : j ∈ D) (old : ∀ i ∈ E, Q i (T (place D i))) (new : Q j b) :
    ∀ i ∈ insert j E, Q i (update T (place D j) b (place D i)) := fun i hi => by
  by_cases c : i = j
  · subst c; rwa [update_self]
  · have hi := (mem_insert.1 hi).resolve_left c
    rw [update_of_ne fun e => c (place_inj (hE hi) hj e)]; exact old i hi
/-- The entries of the parties that wait stay. -/
theorem upd_left (hj : j ∈ D) (old : ∀ i ∈ D \ E, Q i (T (place D i))) :
    ∀ i ∈ D \ insert j E, Q i (update T (place D j) b (place D i)) := fun i hi => by
  simp only [mem_sdiff, mem_insert, not_or] at hi
  rw [update_of_ne fun e => hi.2.1 (place_inj hi.1 hj e)]; exact old i (mem_sdiff.2 ⟨hi.1, hi.2.2⟩)
end
variable {g : (z : Bytes ⊕ GIn G) → Low G z} {e : Roles G} {u : Draws G} {nm : Party G → Party G → PairKey}
variable (g) in
abbrev padOf (j : Party G) : Dig × Cover := hv g (.commit (.piece [] j) 0)
variable (g nm) in
abbrev stream (j i : Party G) : Share := hv g (.pair (nm j i) (.deal [] j i (padOf g j).1))
variable (g u nm) in
abbrev offerOf (j : Party G) : (Dig × Cover) × (Party G → Share) :=
  (((padOf g j).1, ofPlain (image u.a.2 (u.x j)) + (padOf g j).2), padded G.T j (modq (u.x j).1) (stream g nm j))

set_option maxHeartbeats 800000 in
theorem key_run (J : Core I K g u.a e.D) (ok : e.Ok) (pos : Possible e u) (turn : hv g (.turn (kidAt e g)) = u.turn)
    (sym : ∀ i ∈ e.D, ∀ j ∈ e.D, nm i j = nm j i) {P}
    (hp : ∀ k t, Kept g e u nm (stream g nm) k → Keyed e u nm (stream g nm) k t → P k t) :
    J.W (makeKey e u.a) ({ Mem.empty with named := nm }, ⟨Mem.named, 0, 0, 0⟩) P := by
  have hT : G.T ≤ #e.D := ok.1.trans (card_le_card ok.2.1)
  let OF (i : Party G) : Offer G := ⟨[], i, (offerOf g u nm i).1⟩
  unfold makeKey
  refine J.bind (J.among' (offerOf g u nm) (fun E s => Base nm s ∧ s.1.next = #E ∧ s.1.opened = [] ∧
    ∀ i ∈ E, s.1.offers (place e.D i) = some (OF i)) ?_ ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, by simp⟩ ?_)
  · rintro E hE j hj hn hc ⟨m, s⟩ ⟨⟨b1, b2, b3⟩, n, o, f⟩
    dsimp only at b1 b2 b3 n o f
    refine J.ask ⟨rfl, hj⟩ (gets_offer (ok.2.2.2.2.1 j hj j le_rfl) b2 b3 (pos.1 j hj) ⟨by rw [b1], ⟨b1, b2, b3⟩, ?_, o, ?_⟩)
    · rw [card_insert_of_notMem hn, ← n]; rfl
    · dsimp only [Mem.afterOffer]; rw [n, hc]
      exact upd_done (Q := fun i b => b = some (OF i)) hE hj f rfl
  rintro o ⟨m, s⟩ ho ho' ⟨b, n, op, f⟩
  dsimp only
  have kid : hv g (.key ⟨[], e.D, fun j => (o j).1.1, [], []⟩) = kidAt e g := by
    refine congrArg (fun ds => hv g (.key ⟨[], e.D, ds, [], []⟩)) (funext fun j => ?_)
    split_ifs with hj
    exacts [congrArg (·.1.1) (ho j hj), congrArg (·.1.1) (ho' j hj)]
  rw [← kid] at turn
  refine J.bind (J.hashG (J.bind (J.hashG ?_)))
  rw [turn]
  generalize hp' : (⟨[], e.D, fun j => (o j).1.1, [], []⟩ : Opening G) = p at kid turn ⊢
  have pD : p.D = e.D := hp' ▸ rfl
  have pg : p.grp = [] := hp' ▸ rfl
  have pds0 : (fun j => (o j).1.1) = p.ds := hp' ▸ rfl
  have pt : p.terms = [] := hp' ▸ rfl
  have pds : ∀ j ∈ e.D, p.ds j = (padOf g j).1 := fun j hj => hp' ▸ congrArg (·.1.1) (ho j hj)
  generalize hs : ∑ j ∈ e.D, rot (byPlace e.D u.turn j) (o j).1.2 = sum
  let K0 (i : Party G) : Key G := newKey p (OF i) sum (hv g (.key p))
  refine J.bind (J.among' 0 (fun E s => Base nm s ∧ s.1.next = #e.D ∧ s.1.opened.length = #E ∧
    (∀ i ∈ e.D \ E, s.1.offers (place e.D i) = some (OF i)) ∧ ∀ i ∈ E, s.1.keys (place e.D i) = some (K0 i)) ?_
    ⟨b, n, congrArg List.length op, by simpa using f, by simp⟩ ?_)
  · rintro E hE j hj hn hc ⟨m, s⟩ ⟨b, n, o, f, k⟩
    refine J.does trivial (do_open (f j (mem_sdiff.2 ⟨hj, hn⟩)) ⟨pg.symm, pD ▸ hj, pD ▸ hT, (pds j hj).symm,
      (o.trans hc).trans_lt ((place_lt hj).trans_le ok.2.2.2.1)⟩ ⟨congrFun b.2.2 _, b, n, ?_, ?_, ?_⟩)
    · rw [card_insert_of_notMem hn, ← o]; rfl
    · exact upd_left (Q := fun i b => b = some (OF i)) hj f
    · exact upd_done (Q := fun i b => b = some (K0 i)) hE hj k rfl
  clear b n op f m s
  rintro sp ⟨m, s⟩ hsp - ⟨b, n, -, -, k⟩
  let tg (i j : Party G) : Tag := hv g (.pair (nm i j) (.tag (hv g (.key p)) i j (.agree sum)))
  let I0 (s : St G) : Prop := Base nm s ∧ s.1.next = #e.D ∧ ∀ i ∈ e.D, s.1.keys (place e.D i) = some (K0 i)
  refine J.bind (J.among' (fun i j => if j ∈ e.D.erase i then tg i j else 0) (fun _ => I0) ?_ ⟨b, n, k⟩ ?_)
  · intro _ _ i hi _ _ s hs
    refine J.among (tg i) (fun _ => I0) ?_ hs fun t ht => ⟨rfl, ht⟩
    rintro _ - j - - - ⟨m, s⟩ ⟨b, n, k⟩
    exact J.does trivial (do_agree (k i hi) rfl ⟨by rw [b.2.1, show m.named = nm from b.1]; rfl, b, n, k⟩)
  clear b n k m s
  rintro tag ⟨m, s⟩ htag - ⟨b, n, k⟩
  let dealt (i : Party G) : Share := ∑ j ∈ e.D, rot (byPlace e.D u.turn j) ((o j).2 i)
  have ht : plain (sum - ∑ j ∈ e.D, rot (byPlace e.D u.turn j) (padOf g j).2) = key e u := by
    rw [← hs, sum_congr rfl fun j hj => by rw [ho j hj]]
    exact (sums G e.D _ _).1 _
  let r : Vouch G := ⟨e.D, hv g (.key p), (PK.of u.a (key e u)).encode, []⟩
  have pk : pkAt g u.a.1 u.a.2 p (hv g (.key p)) sum sp = r.pk := by
    rw [pkAt, pD, pg, turn, sum_congr rfl fun j hj => by rw [padsAt, if_pos hj, hsp j hj]]
    exact congrArg (fun t => (PK.of u.a t).encode) ht
  have vouch (i) : (K0 i).vouch r.pk = r := by simp only [Key.vouch, K0, newKey, pD, pt, r]
  let v (i : Party G) : Tag := tagAt g (nm i) i [] e.D p.ds r (byPlace e.D u.turn) (dealt i)
  let K1 (i : Party G) : Key G := { K0 i with done := some (r.pk, v i) }
  let K2 (i : Party G) : Key G := { K1 i with checked := true }
  have share (i) (hi : i ∈ e.D) : shareAt g (nm i) i [] e.D p.ds (byPlace e.D u.turn) (dealt i) = shareOf e u (stream g nm) i := by
    rw [shareAt, shareOf]
    exact congrArg₂ (· + ·) (sum_congr rfl fun j hj => by rw [ho j hj])
      (sum_congr rfl fun j hj => by rw [if_pos hj, pds j hj, sym i hi j hj])
  refine J.bind (J.among' v (fun E s => Base nm s ∧ s.1.next = #e.D ∧ (∀ i ∈ e.D \ E, s.1.keys (place e.D i) = some (K0 i)) ∧
    (∀ i ∈ E, s.1.keys (place e.D i) = some (K1 i)) ∧
    ∀ i ∈ E, s.2.F (place e.D i) = shareOf e u (stream g nm) i) ?_ ⟨b, n, by simpa using k, by simp, by simp⟩ ?_)
  · rintro E hE j hj hn hc ⟨m, s⟩ ⟨b, n, k, k', f⟩
    refine J.does trivial (finishes (K := nm) (k j (mem_sdiff.2 ⟨hj, hn⟩)) rfl (b.2.1 ▸ b.1) (fun i hi => ?_) fun pk' v' F e1 e2 e3 => ?_)
    · have hi : i ∈ e.D := pD ▸ hi
      show (hv g (.commit (.piece p.grp i) (sp i))).1 = p.ds i
      rw [pg, hsp i hi, pds i hi]; rfl
    obtain rfl : pk' = r.pk := e1.trans pk
    rw [vouch] at e2
    dsimp only [K0, OF, newKey] at e2 e3
    rw [pD, pg, turn] at e2 e3
    obtain rfl : v' = v j := e2
    exact ⟨rfl, b, n, upd_left (Q := fun i b => b = some (K0 i)) hj k,
      upd_done (Q := fun i b => b = some (K1 i)) hE hj k' rfl,
      upd_done (Q := fun i b => b = shareOf e u (stream g nm) i) hE hj f (e3.trans (share j hj))⟩
  clear b n k m s
  rintro v' ⟨m, s⟩ hv' - ⟨b, n, -, k, f⟩
  dsimp only at f
  refine J.bind (J.among' (fun _ => ()) (fun E t => Base nm t ∧ t.1.next = #e.D ∧ t.2 = s ∧
    (∀ i ∈ e.D \ E, t.1.keys (place e.D i) = some (K1 i)) ∧
    ∀ i ∈ E, t.1.keys (place e.D i) = some (K2 i)) ?_
    ⟨b, n, rfl, by simpa using k, by simp⟩ ?_)
  · rintro E hE j hj hn hc ⟨m, s'⟩ ⟨b, n, es, k, k'⟩
    obtain rfl : s = s' := es.symm
    refine J.does trivial (do_check (k j (mem_sdiff.2 ⟨hj, hn⟩)) rfl rfl (fun i hi => does_take ?_) ⟨rfl, b, n, rfl,
      upd_left (Q := fun i b => b = some (K1 i)) hj k,
      upd_done (Q := fun i b => b = some (K2 i)) hE hj k' rfl⟩)
    have hi : i ∈ e.D.erase j := pD ▸ hi
    rw [htag i (mem_of_mem_erase hi), b.2.1, show m.named = nm from b.1]
    dsimp only [K2, K1, K0, OF, newKey]
    rw [if_pos (mem_erase.2 ⟨(ne_of_mem_erase hi).symm, hj⟩), sym j hj i (mem_of_mem_erase hi)]
  clear b n k m
  rintro - ⟨m, s'⟩ - - ⟨b, n, es, -, k⟩
  obtain rfl : s = s' := es.symm
  refine J.bind (J.among' (padOf g) (fun _ t => t = (m, s)) ?_ rfl ?_)
  · rintro _ - j hj - - _ rfl
    exact J.hashG ⟨by rw [hsp j hj]; rfl, rfl⟩
  rintro pad _ hpad - rfl
  rw [sum_congr rfl fun j hj => by rw [hpad j hj], ht, pds0]
  refine J.pure (hp _ _ ⟨⟨rfl, rfl, rfl, rfl⟩, kid, fun i hi => ⟨share i hi, hv' i hi⟩⟩ ⟨b, n, fun i hi =>
    ⟨⟨_, k i hi, rfl, rfl, rfl, ⟨_, rfl⟩, vouch i, fun _ => ?_⟩, f i hi⟩⟩)
  dsimp only [K2, K1, K0, OF, newKey]; rw [pD]
end Flurry.Wit.Full
