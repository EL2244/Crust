import MoulinMajority.Sealed.Adaptive.Moves.Proof.CoreStoreB
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (answers batchAt spend phaseAt commons Like Shade rooted Late lastOf spent Stocked Grown)
variable {G : Setup} {α β : Type} {W : Gear G}
variable {w : Both W} {m : ℕ} {i j : Party G} {o : Origin G} {v : Dig} {r : Broadcast G} {H : Path G} {f : Formed G} {E : Party G → Prop}
open MoulinMajority.Adaptive.Sealed.OnBytes.Core (lookup_mem lookup_at lookup_ne mem_honest Heard' echoIn Plain)
/-- Only the late runs that C names have moved, and the shares new were stored. -/
structure Wrote (C : ℕ → Prop) (new : Shares G) (z z' : GameState G) : Prop where
  (early : z'.1 = z.1) (len : z'.2.runs.length = z.2.runs.length) (late : ∀ n, ¬ C n → z'.2.runs[n]? = z.2.runs[n]?) (tags : z.2.tags ⊆ z'.2.tags)
  (plain : Plain z z') (stored : z'.2.stored = new ++ z.2.stored)
variable {C : ℕ → Prop} {new : Shares G} {z z' : GameState G}
theorem Wrote.mirror (h : Wrote C new z z') {r₁ spent p} {mm : Memory G} (mi : Mirror z r₁ spent p mm) (n : ∀ c ∈ p.load, ¬ C c) : Mirror z' r₁ spent p mm := by
  unfold Mirror OnBytes.Core.Mirror at mi ⊢
  split at mi
  · rwa [h.early]
  · obtain ⟨c, mc, a, ha, l⟩ := mi; exact ⟨c, mc, a, (h.late c (n c mc)).trans ha, l⟩
  · exact mi
theorem Wrote.tagAt (h : Wrote C new z z') {r₁ k y} {mm : Memory G} (u : tagAt z r₁ mm k y) : tagAt z' r₁ mm k y := by
  unfold Core.tagAt OnBytes.Core.tagAt at u ⊢
  split at u
  exacts [h.tags u, h.early ▸ u, u]
theorem mirror_load {r₁ spent p} {mm : Memory G} (mi : Mirror z r₁ spent p mm) (s : (mm.phases 0).isSome) : ∃ c, p.load = some c := by
  unfold Mirror OnBytes.Core.Mirror at mi
  split at mi
  · rename_i e _; rw [e] at s; cases s
  · obtain ⟨c, mc, -⟩ := mi; exact ⟨c, mc⟩
  · exact mi.elim
/-- The parties of L take the reply r, one after the other. -/
theorem write_loop (hG : G.Ok) {g : Fix G} (sd : Sound g) {K : Lens G} {root : Root G} {rid v : Dig} {key : KeyInfo} {u used}
    (O : Party G → Origin G) (P : Party G → Path G) (B : Party G → Base G) (c : Party G → ℕ) (x : Party G → Vals)
    (L : List (Party G)) (nd : (L.map c).Nodup)
    (all : ∀ j ∈ L, (O j).x.i = j ∧ (O j).x.rid = rid ∧ Seated (O j) ∧ (B j).load = some (c j) ∧ Sent W g K (O j) (P j) ∧
      wrote g K (O j) ((r, 0, v) :: P j) = some (key, x j)) : ∀ d z, Tidy d z →
    (∀ j ∈ L, Mirror z (firstOf root rid) (fun _ => False) (B j) (runAt W g K (O j) (P j)).2 ∧ ∀ z', z.1.tags ⊆ z'.1.tags → z.2.tags ⊆ z'.2.tags →
      Heard' z' (firstOf root rid) (runAt W g K (O j) (P j)).2 j r 0) → ∃ d' z',
    (∀ (b : Books W) (F : Party G → PUnit → Work W (ForInStep PUnit)), (∀ j ∈ L, ∀ σ y σ', rights g (deed (.next (c j) r 0)) σ = .pure (y, σ') →
      acts g (F j ⟨⟩) b σ = .pure ((.yield ⟨⟩, b), σ')) → acts g (forIn L PUnit.unit F) b (d, z, u, used) = .pure ((⟨⟩, b), d', z', u, used)) ∧ Tidy d' z' ∧ d'.sids = d.sids ∧
    Wrote (· ∈ L.map c) (L.map fun j => (j, key, x j)).reverse z z' ∧
    ∀ j ∈ L, Mirror z' (firstOf root rid) (fun _ => False) (B j) (runAt W g K (O j) ((r, 0, v) :: P j)).2 := by
  induction L with
  | nil => exact fun d z td _ => ⟨d, z, fun _ _ _ => acts_pure .., td, rfl, ⟨rfl, rfl, fun _ _ => rfl, List.Subset.refl _, ⟨fun _ => le_rfl, fun _ u => .inl u⟩, rfl⟩, nofun⟩
  | cons j L ih =>
    intro d z td now
    obtain ⟨nj, nd⟩ := List.nodup_cons.1 nd
    obtain ⟨e₁, e₂, st, ld, sn, wr⟩ := all j (.head _)
    obtain ⟨mi, hd⟩ := now j (.head _)
    obtain ⟨y, d₁, z₁, run, mv, td₁, s₁, a₁, pl, ln, sto, mi₁⟩ := game_write (u := u) (used := used) hG td st ld (e₂ ▸ mi) sn wr
      (by rw [e₁, e₂]; exact hd z (List.Subset.refl _) (List.Subset.refl _))
    have w₁ : Wrote (· = c j) [(j, key, x j)] z z₁ := ⟨a₁, ln, fun n u => (lt_or_ge n z.2.runs.length).elim (fun l => mv.late n l fun e => u (Option.some.inj e))
      fun l => by rw [List.getElem?_eq_none l, List.getElem?_eq_none (ln ▸ l)], mv.tags', pl, by rw [sto, e₁]; rfl⟩
    obtain ⟨d₂, z₂, run₂, td₂, s₂, w₂, mi₂⟩ := ih nd (fun k m => all k (.tail _ m)) d₁ z₁ td₁ fun k m =>
      ⟨w₁.mirror (now k (.tail _ m)).1 fun n u e => nj (by
          rw [(all k (.tail _ m)).2.2.2.1] at u; cases u; exact e ▸ List.mem_map_of_mem m),
        fun z' u u' => (now k (.tail _ m)).2 z' (a₁ ▸ u) (List.Subset.trans mv.tags' u')⟩
    refine ⟨d₂, z₂, fun b F body => ?_, td₂, s₂.trans s₁, ⟨w₂.early.trans a₁, w₂.len.trans ln, fun n u => ?_, List.Subset.trans w₁.tags w₂.tags,
      ⟨fun F => (w₂.plain.1 F).trans (pl.1 F), fun τ u => (w₂.plain.2 τ u).elim (pl.2 τ) .inr⟩, by rw [w₂.stored, w₁.stored]; simp⟩, fun k m => ?_⟩
    · rw [List.forIn_cons]; exact (acts_then _ (body j (.head _) _ _ _ run)).trans (run₂ b F fun k m => body k (.tail _ m))
    · exact (w₂.late n fun m => u (.tail _ m)).trans (w₁.late n fun e => u (e ▸ .head _))
    · rcases List.mem_cons.1 m with rfl | m
      · exact w₂.mirror (e₂ ▸ mi₁) fun n u e => nj (by rw [ld] at u; cases u; exact e)
      · exact mi₂ k m
namespace Both
/-- The relation after the first write under rid. -/
theorem Inv.written (h : w.Inv m) (A : w.s.Good) {rid t root key d'} {x : Party G → Vals} {L : List (Party G)} (nd : L.Nodup) (kb : ¬ isBatch t)
    (mem : ∀ j, j ∈ L ↔ j ∈ storers t \ G.corrupt) (fresh : rid ∉ w.B.stored) (rt : w.B.roots.lookup rid = some (t, root)) (no : key.runNo = code rid)
    (td : Tidy d' z') (sids : d'.sids = w.d.sids) (wz : Wrote C (L.map fun j => (j, key, x j)).reverse w.z z')
    (hC : ∀ n, C n → ∃ j ∈ L, ∃ p, w.B.base.lookup (rid, j) = some p ∧ p.load = some n) {u v'}
    (all : ∀ j ∈ L, ∃ o H p, o.t = t ∧ o.x.rid = rid ∧ H.length + 2 = writeK t ∧ w.Poised j o u H r root p ∧ w.wrote o ((r, 0, v') :: H) = some (key, x j) ∧
      Mirror z' (firstOf root rid) (fun _ => False) p (w.A o ((r, 0, v') :: H)).2)
    (said : ∀ l ∈ everyone t \ G.corrupt, ∃ b, w.Spoke u l b ∧ ∀ k, r.list l = b.entry k) :
    Inv { w with B := { w.B with stored := rid :: w.B.stored }, d := d', z := z' } m := by
  obtain ⟨st, nm, so, sl, rc, tg, ph, rn, pr⟩ := id h
  have sub {y} (u : y ∈ w.z.2.stored) : y ∈ z'.2.stored := wz.stored ▸ List.mem_append_right _ u
  have back {y} (u : y ∈ z'.2.stored) : (∃ j ∈ L, y = (j, key, x j)) ∨ y ∈ w.z.2.stored := by
    rw [wz.stored] at u
    exact (List.mem_append.1 u).imp_left fun u => let ⟨j, m, e⟩ := List.mem_map.1 (List.mem_reverse.1 u); ⟨j, m, e.symm⟩
  have old {k y} (u : (k, key, y) ∈ w.z.2.stored) : False := let ⟨rid', m, e⟩ := (so.once _ u).1; fresh (code_inj (no.symm.trans e) ▸ m)
  have kept {rid' k p r₁ spent mm} (n : ¬ (rid' = rid ∧ k ∈ L)) (u : w.B.base.lookup (rid', k) = some p) (mi : Mirror w.z r₁ spent p mm) : Mirror z' r₁ spent p mm :=
    wz.mirror mi fun c mc q => by
      obtain ⟨j, mj, p', bp, ld⟩ := hC c q
      cases (ph.loads _ _ _ bp ld).2.2 _ _ u mc; exact n ⟨rfl, mj⟩
  refine ⟨{ st with tidy := td, room := ?_, caps := ?_, signed := fun τ mτ S key k ts msg past q ne => ?_ }, { nm with },
    { so with
      made := fun i hi y my => ?_, game := fun i hi y my => ?_, once := fun y my => ?_, began := fun rid' u => ?_
      logged := fun a b c d n k u e => (so.logged a b c d n k u e).imp_right fun q k mk => (q k mk).imp fun _ => sub }, { sl with },
    { rc with view := fun v k f hk u => ?_ }, { tg with true := fun v k y hk s => ?_ },
    { ph with begun := fun v₀ k n hk q => ?_, loads := fun k p n q ld => ?_, below := fun c n q => wz.len ▸ ph.below c n q },
    { rn with base := fun rid' k p hk q => ?_, roots := fun rid' t' root' q => ?_, sids := fun rid' => sids ▸ rn.sids rid' }, pr⟩
  · have := st.room; have : spent z'.2 ≤ spent w.z.2 := sup_mono_fun fun F _ => wz.plain.1 F
    rw [← wz.early] at *; dsimp only at *; omega
  · have := st.caps; rwa [← wz.early] at this
  · refine (wz.plain.2 τ mτ).elim (fun u => st.signed τ u S key k ts msg past q ne) fun u => (ne ?_).elim
    exact u ⟨S, key, k, by rw [q]⟩ _ (by rw [q]; rfl)
  · obtain ⟨p₁, o, v, H, p₂, p₃, p₄, p₅, p₆⟩ := so.made i hi y my; exact ⟨p₁, o, v, H, p₂, p₃, p₄, p₅, .tail _ p₆.1, p₆.2⟩
  · obtain ⟨p₁, p₂⟩ := so.game i hi y my
    refine ⟨fun k mk => (p₁ k mk).imp fun _ => sub, fun s u => (back u).elim (fun ⟨j, _, e⟩ => ?_) (p₂ s)⟩
    obtain ⟨y₀, m₀, rfl⟩ := List.mem_map.1 (show y ∈ (w.S.desk i).named.map (·.2) from my)
    obtain ⟨-, o, v, H, a, -, wr, -, sto, -⟩ := so.made i hi y₀ m₀
    have kb' := wrote_kind wr
    have := (key_wrote kb' a.2.2.1 a.mem ((wrote_key kb').symm.trans wr)).2.2.2.2.2.1
    rw [show y₀.2.1 = key from congrArg (·.2.1) e, no] at this
    exact (fresh (code_inj this ▸ sto)).elim
  · rcases back my with ⟨j, mj, rfl⟩ | my
    · refine ⟨⟨rid, .head _, no⟩, fun s u => (back u).elim (fun ⟨k, _, e⟩ => ?_) fun u => (old u).elim⟩
      cases e; rfl
    · obtain ⟨⟨rid', p₁, p₂⟩, p₃⟩ := so.once y my
      refine ⟨⟨rid', .tail _ p₁, p₂⟩, fun s u => (back u).elim (fun ⟨k, _, e⟩ => ?_) (p₃ s)⟩
      obtain ⟨a, b, c⟩ := y; cases e; exact (old my).elim
  · rcases List.mem_cons.1 u with rfl | u
    · exact ⟨t, root, rt, kb, fun j mj => let ⟨o, H, _, e₁, e₂, e₃, po, _⟩ := all j ((mem j).2 mj); ⟨o, _, H, po.at', e₂, po.opened, po.sent, e₃⟩⟩
    · exact so.began rid' u
  · obtain ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, q₄, q₅⟩ := rc.view v k f hk u
    exact ⟨o, r, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈, p₉, q₁, q₂, q₃, fun c => .tail _ (q₄ c), q₅⟩
  · exact (tg.true v k y hk s).imp_left fun ⟨o, H, p₁, p₂, p₃, p₄, p₅⟩ => ⟨o, H, p₁, p₂, p₃, p₄, fun a b c => let ⟨root, u, u'⟩ := p₅ a b c; ⟨root, u, wz.tagAt u'⟩⟩
  · obtain ⟨o, th, H, a, ts, msg, root', p₁, p₂, p₃, ⟨a', ha, p₄⟩, p₅⟩ := ph.begun v₀ k n hk q
    refine ⟨o, th, H, a, ts, msg, root', p₁, p₂, p₃, ⟨a', (wz.late n fun c => ?_).trans ha, p₄⟩, fun X s => ?_⟩
    · obtain ⟨j, -, p', bp, ld⟩ := hC n c; exact (ph.loads _ _ _ bp ld).2.1 _ q
    · obtain ⟨v₁, y₁, q₁, q₂, q₃, q₄, q₅⟩ := p₅ X s
      exact ⟨v₁, y₁, q₁, q₂, q₃, fun s ms ec => wz.tags (q₄ s ms ec), q₅⟩
  · have := ph.loads k p n q ld; exact ⟨wz.len ▸ this.1, this.2⟩
  · obtain ⟨o, root', v, H, p₁, p₂, p₃, p₄, p₅, p₆, p₇⟩ := rn.base rid' k p hk q
    refine ⟨o, root', v, H, p₁, p₂, p₃, p₄, p₅, p₆, fun nf => ?_⟩
    obtain ⟨q₁, q₂, q₃, q₄, q₅⟩ := p₇ nf
    refine ⟨q₁, q₂, q₃, q₄, ?_⟩
    by_cases n : rid' = rid ∧ k ∈ L
    · obtain ⟨rfl, mk⟩ := n
      obtain ⟨o', H', p', e₁, e₂, e₃, po, wr, mi⟩ := all k mk
      have lw := lock_write t
      have ne : H' ≠ [] := fun c => by rw [c] at e₃; simp at e₃; omega
      obtain ⟨dry, -⟩ := last_stage po.at' (e₁ ▸ kb) po.sent (e₁ ▸ e₃)
      obtain ⟨sf, rfl⟩ := q₄ u o' H' po.at' e₂ ne po.opened dry
      have ne' : H ≠ [] := fun c => ne (List.eq_nil_of_suffix_nil (c ▸ sf))
      obtain rfl : H' = H := sf.eq_of_length_le (po.top v o' H p₃ rfl ne' q₁ q₃).1.length_le
      cases p₃.hash po.at' ne
      cases (e₂ ▸ po.base).symm.trans q
      rw [rt] at p₁; cases (Prod.mk.inj (Option.some.inj p₁)).2
      rw [if_pos (e₁ ▸ kb)] at q₅ ⊢
      rw [if_neg ne, if_pos ⟨.head _, (writes_iff (e₁ ▸ kb) p₃.2.2.2.1).2 (e₁ ▸ (mem_sdiff.1 ((mem k).1 mk)).1)⟩]
      exact ⟨q₅.1, r, v', _, wr, wz.stored ▸ List.mem_append_left _ (List.mem_reverse.2 (List.mem_map_of_mem mk)),
        fun l ml => let ⟨b, s, e⟩ := said l (e₁ ▸ ml); ⟨b, s, e k⟩, mi⟩
    by_cases b : isBatch o.t
    · rw [if_neg (not_not.2 b)] at q₅ ⊢
      split_ifs at q₅ ⊢
      · obtain ⟨r', list, th, s₁, s₂, s₃, s₄, s₅⟩ := q₅; exact ⟨r', list, th, s₁, s₂, s₃, kept n q s₄, s₅⟩
      · exact ⟨q₅.1, kept n q q₅.2⟩
    rw [if_pos b] at q₅ ⊢
    refine ⟨q₅.1, ?_⟩
    replace q₅ := q₅.2
    by_cases c : H = []
    · rw [if_pos c] at q₅ ⊢; exact kept n q q₅
    rw [if_neg c] at q₅ ⊢
    have iff : rid' ∈ rid :: w.B.stored ∧ Writes o.t k ↔ rid' ∈ w.B.stored ∧ Writes o.t k := and_congr_left fun wk =>
      ⟨fun u => (List.mem_cons.1 u).resolve_left fun e => n ⟨e, (mem k).2 (mem_sdiff.2 ⟨by
        rw [e, rt] at p₁; rw [(Prod.mk.inj (Option.some.inj p₁)).1]; exact (writes_iff b p₃.2.2.2.1).1 wk, p₃.2.1⟩)⟩, .tail _⟩
    by_cases e : rid' ∈ w.B.stored ∧ Writes o.t k
    · rw [if_pos e] at q₅; rw [if_pos (iff.2 e)]
      obtain ⟨r', v₁, y, s₁, s₂, s₃, s₄⟩ := q₅; exact ⟨r', v₁, y, s₁, sub s₂, s₃, kept n q s₄⟩
    · rw [if_neg e] at q₅; rw [if_neg fun u => e (iff.1 u)]; exact kept n q q₅
  · have := rn.roots rid' t' root' q
    unfold Rooted Tabled at this ⊢; rwa [← wz.early] at this
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves.Core
