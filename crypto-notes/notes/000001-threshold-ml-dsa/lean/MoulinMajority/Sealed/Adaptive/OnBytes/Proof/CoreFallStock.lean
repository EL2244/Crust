import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CoreFallAmong
import MoulinMajority.Sealed.Adaptive.Proof.Inner.Falls
/-! # A fall: the shelf, the vault and the shares -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V} {w : Both D} {m : ℕ} {j : Party G}
variable {g : Fix G}

/-- The shelf keeps its seeds and shows more true keys. -/
def More (g : Fix G) (u u' : Shelf G) : Prop := u'.sown = u.sown ∧ Grown g u u'
/-- The key of the pair is shown, if it is listed. -/
def Out' (rid : Dig) (p : Party G × Party G) (u : Shelf G) : Prop := u.Listed rid p → ∃ y ∈ u.keys, (y.1, y.2.1) = (rid, p)
theorem More.refl (u : Shelf G) : More g u u := ⟨rfl, @Grown.refl (at' ([] : List (Party G))) _ _ u⟩
theorem More.trans {u u' u'' : Shelf G} (h : More g u u') (h' : More g u' u'') : More g u u'' :=
  ⟨h'.1.trans h.1, @Grown.trans (at' ([] : List (Party G))) _ _ _ _ _ h.2 h'.2⟩
theorem Out'.more {rid p} {u u' : Shelf G} (h : Out' rid p u) (h' : More g u u') : Out' rid p u' := fun l =>
  let ⟨y, m, e⟩ := h ((@Grown.lists (at' ([] : List (Party G))) _ _ _ _ h'.2 _ _).1 l); ⟨y, h'.2.sub m, e⟩
/-- A loop whose steps change the shelf alone. -/
theorem loop_more {f : α → PUnit → Calls G (ForInStep PUnit)} (Q : α → Shelf G → Prop) (mono : ∀ a u u', Q a u → More g u u' → Q a u') (l : List α)
    (h : ∀ a ∈ l, ∀ u, ∃ u', More g u u' ∧ Q a u' ∧ ∀ (c : Bad) z, rights g (f a ⟨⟩) (z, u) = .pure (.yield ⟨⟩, z, u')) (u : Shelf G) :
    ∃ u', More g u u' ∧ (∀ a ∈ l, Q a u') ∧ ∀ (c : Bad) z, rights g (forIn l PUnit.unit f) (z, u) = .pure (⟨⟩, z, u') := by
  induction l generalizing u with
  | nil => exact ⟨u, .refl u, nofun, fun _ _ => rfl⟩
  | cons a l ih =>
    obtain ⟨u₁, m₁, q₁, r₁⟩ := h a (.head _) u
    obtain ⟨u₂, m₂, q₂, r₂⟩ := ih (fun b mb => h b (.tail _ mb)) u₁
    refine ⟨u₂, m₁.trans m₂, fun b mb => (List.mem_cons.1 mb).elim (fun e => e ▸ mono a _ _ q₁ m₂) (q₂ b), fun c z => ?_⟩
    rw [List.forIn_cons]; exact (rights_then _ (r₁ c z)).trans (r₂ c z)
theorem show_key (rid p) (u : Shelf G) : ∃ y u', More g u u' ∧ Out' rid p u' ∧ ∀ (c : Bad) z, rights g (aid (.showKey rid p)) (z, u) = .pure (y, z, u') := by
  by_cases l : u.Listed rid p
  · refine ⟨g (.inl (.key rid p)), { u with keys := u.keys ++ [(rid, p, g (.inl (.key rid p)))] },
      ⟨rfl, rfl, rfl, List.subset_append_left .., fun y my => (List.mem_append.1 my).imp_right fun e => by rw [List.mem_singleton.1 e]⟩,
      fun _ => ⟨_, List.mem_append_right _ (.head _), rfl⟩, fun c z => ?_⟩
    show fixed g ((_ <$> up (Aid.serve _ _)) >>= _) = _
    rw [Aid.serve, if_pos l]; rfl
  · refine ⟨0, u, .refl u, fun e => (l e).elim, fun c z => ?_⟩
    show fixed g ((_ <$> up (Aid.serve _ _)) >>= _) = _
    rw [Aid.serve, if_neg l]; rfl
theorem rights_settling (b : Books D) (o : Bad) (y : Shown G) (u : Shelf G) : ∃ u', More g u u' ∧
    (∀ r ∈ b.roots, j ∈ r.2.1.parties → (y.rows.lookup (sidOf r.2.1 r.2.2 r.1)).isSome → ∀ k ∈ @honest G o r.2.1.parties, Out' r.1 (pairOf j k) u') ∧
    ∀ (c : Bad) z, rights g (@settling G V D b o j y) (z, u) = .pure (⟨⟩, z, u') := by
  unfold settling
  generalize hf : (fun (x : Dig × Task G × (Party G → ℕ ⊕ ℕ)) (_ : PUnit) => _) = f
  generalize hf' : (fun (x : (Dig × Task G × (Party G → ℕ ⊕ ℕ)) × Private G × (ℕ → Pair)) (_ : PUnit) => _) = f'
  obtain ⟨u₁, m₁, q₁, r₁⟩ := loop_more (g := g) (f := f)
    (fun r u => (y.rows.lookup (sidOf r.2.1 r.2.2 r.1)).isSome → ∀ k ∈ @honest G o r.2.1.parties, Out' r.1 (pairOf j k) u)
    (fun _ _ _ q mo s k mk => (q s k mk).more mo) (b.roots.filter (j ∈ ·.2.1.parties)) (fun ⟨rid, t, root⟩ _ u => by
      subst hf
      rcases e : y.rows.lookup (sidOf t root rid) with _ | row
      · exact ⟨u, .refl u, by simp [e], fun c z => by simp only [e]; rfl⟩
      obtain ⟨u', mo, q, r⟩ := loop_more (g := g) (f := fun k _ => do
          aid (.setStreams rid j k (row k).1); aid (.setStreams rid k j (row k).2); let _ ← aid (.showKey rid (pairOf j k)); pure (.yield ⟨⟩))
        (fun k u => Out' rid (pairOf j k) u) (fun _ _ _ q mo => q.more mo) (@honest G o t.parties) (fun k _ u => by
          obtain ⟨_, u', mo, q, r⟩ := show_key (g := g) rid (pairOf j k) u
          exact ⟨u', mo, q, fun c z => (rights_then (a := ()) (σ' := (z, u)) _ rfl).trans ((rights_then (a := ()) (σ' := (z, u)) _ rfl).trans
            (rights_then _ (r c z)))⟩) u
      exact ⟨u', mo, fun _ => q, fun c z => by simp only [e]; exact rights_then _ (r c z)⟩) u
  obtain ⟨u₂, m₂, -, r₂⟩ := loop_more (g := g) (f := f') (fun _ _ => True) (fun _ _ _ _ _ => trivial)
    ((b.roots.filter fun r => (r.2.2 j).isLeft).zip y.prep.reverse) (fun ⟨r, own⟩ _ u => ⟨u, .refl u, trivial, fun c z => by
      subst hf'
      rcases e : b.base.lookup (r.1, j) with _ | p
      · simp only [e]; rfl
      simp only [e]
      refine rights_then (a := 0) (σ' := (z, u)) _ ?_
      cases p.drawn.filter fun _ => p.rounds
      · rfl
      · exact rights_each fun _ => rfl⟩) u₁
  exact ⟨u₂, m₁.trans m₂, fun r mr mj s k mk => (q₁ r (List.mem_filter.2 ⟨mr, decide_eq_true mj⟩) s k mk).more m₂,
    fun c z => (rights_then _ (r₁ c z)).trans (rights_then _ (r₂ c z))⟩
theorem rights_fell [Bad] (k : Vault G) (σ) : rights g (k.fell cell j) σ = .pure (k.fellAt g j, σ) :=
  rights_then _ (rights_mapM (v := fun x : Party G × Source => (⟨j, x.2, g (.inl (.drawn j x.2)), g (.inl (.secret j x.2))⟩ : Drawn G)) _ fun _ _ => rfl)
namespace Both
theorem Falls.shares (h : w.Falls m j) : sharesOf w.B j (shows w.z j) = mine w.S.recs j := by
  letI := at' w.s.vault.fallen
  obtain ⟨keep, ek⟩ := h.inv.static.keep
  have := refill_mine (z := (⟨[], w.z.1, w.z.2, []⟩ : Stand G)) (j := j) keep
  rw [sharesOf, h.inv.static.pub, h.inv.static.kept, List.map_map, ek, refill_same]; exact this
theorem Falls.stocking (h : w.Falls m j) : ∃ u : Shelf G, u.sown = w.u.sown ∧ u.listed = w.u.listed ∧ Stocked w.g (w.s.vault.fallen ++ [j]) u ∧
    ∀ (c : Bad) z, @acts c G V Unit D w.g (stocking j (shows w.z j)) w.B (z, w.u) =
      .pure ((⟨⟩, { w.B with vault := w.s.vault.fellAt w.g j, left := w.outs j ++ w.B.left }), z, u) := by
  obtain ⟨u, mo, q, r⟩ := rights_settling (g := w.g) (j := j) w.B (at' w.B.vault.fallen) (shows w.z j) w.u
  have ev : w.B.vault = w.s.vault := h.vault
  refine ⟨{ u with fallen := u.fallen ++ [j] }, mo.1, (mo.2.listed :), ?_, fun c z => ?_⟩
  · letI := at' w.s.vault.fallen
    have st := h.inv.static.stock.grown mo.2
    refine ⟨by rw [← st.fallen], st.keys, fun rid p l le op => ?_⟩
    by_cases old : Opened w.s.vault.fallen p
    · exact st.out rid p l le old
    obtain ⟨S, eS, m₁, m₂⟩ := mo.2.lists.1 l
    obtain ⟨⟨t, root⟩, e⟩ := Option.ne_none_iff_exists'.1 fun e => by rw [h.inv.runs.unlisted rid e] at eS; cases eS
    obtain ⟨-, -, -, -, -, -, ⟨S', eS', sub, -⟩, tb⟩ := h.inv.runs.roots rid t root e
    cases eS.symm.trans eS'
    obtain ⟨n₁, n₂⟩ := not_or.1 old
    obtain ⟨k, mk, nk, mj, rfl⟩ : ∃ k ∈ S, k ∉ w.s.vault.fallen ∧ j ∈ S ∧ p = pairOf j k := by
      obtain ⟨a, b⟩ := p
      rcases op with op | op
      · obtain rfl : a = j := List.mem_singleton.1 ((List.mem_append.1 op).resolve_left n₁)
        exact ⟨b, m₂, n₂, m₁, by simp [pairOf, show a ≤ b from le]⟩
      · obtain rfl : b = j := List.mem_singleton.1 ((List.mem_append.1 op).resolve_left n₂)
        exact ⟨a, m₁, n₁, m₂, by simp [pairOf, show a ≤ b from le]⟩
    refine q _ (lookup_mem e) (sub mj) ?_ k ?_ l
    · rw [shows, history_row (by exact mem_union_left _ (sub mj))]; simpa using tb
    · rw [ev]; exact mem_honest.2 ⟨sub mk, fun c => nk ((h.inv.static.fallen k).2 c)⟩
  · refine (acts_then _ (acts_get ..)).trans ((acts_then _ (acts_lift _ (r c z))).trans ((acts_then _ (acts_lift (a := ()) (σ' := (z, _)) _ rfl)).trans
      ((acts_then _ (acts_lift _ (rights_fell ..))).trans ((acts_then _ (acts_lift _ (rights_mapM (v := fun z => (w.B.formed.find? (·.1.2 = (z.1, z.2.2))).elim [] fun x =>
        [(z.1, z.2.1, z.2.2, mark w.g w.K x.1.1 z.2.1 z.2.2 z.1)]) _ fun y _ => ?_))).trans ?_))))
    · cases w.B.formed.find? (·.1.2 = (y.1, y.2.2)) <;> rfl
    · rw [ev]; rfl
end Both
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
