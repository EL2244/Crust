-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepKeyed`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPair
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepPut
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s s₀ : Wires G} {σ σ' : Mach G} {l : Link G} {x : Cut G}

theorem lookup_zip {ι α β : Type} [BEq α] [LawfulBEq α] (key : ι → α) {L : List ι} {out : List (α × β)} (len : out.length = L.length)
    (h : ∀ p ∈ L.zip out, p.2.1 = key p.1) (a : α) :
    (∀ v, out.lookup a = some v → ∃ z, (z, (a, v)) ∈ L.zip out ∧ key z = a) ∧ (a ∈ L.map key → ∃ v, out.lookup a = some v) := by
  induction L generalizing out with
  | nil => obtain rfl := List.length_eq_zero_iff.1 len; simp
  | cons z L ih =>
    obtain _ | ⟨⟨a', v'⟩, out⟩ := out
    · simp at len
    have e : a' = key z := h (z, a', v') (by simp)
    obtain ⟨i1, i2⟩ := ih (out := out) (by simpa using len) fun p m => h p (by simp [m])
    by_cases c : a = a'
    · subst c; simp only [List.lookup_cons_self, Option.some.injEq]
      exact ⟨fun v u => ⟨z, by simp [u], e.symm⟩, fun _ => ⟨_, rfl⟩⟩
    · rw [List.lookup_cons, show (a == a') = false by simpa using c]
      exact ⟨fun v u => (i1 v u).imp fun _ w => ⟨by simp [w.1], w.2⟩, fun m => i2 ((List.mem_cons.1 m).resolve_left (e ▸ c))⟩
theorem ok_ite {α β : Type} {c : Prop} [Decidable c] {p q : W G α} {f : α → W G β} {P : α → Wires G → Mach G → Prop} {Q}
    (h : Ok k g (if c then p else q) s σ P) (u : ∀ a s' σ', ¬ Excused σ' → P a s' σ' → Ok k g (f a) s' σ' Q) :
    Ok k g (if c then p >>= f else q >>= f) s σ Q := by
  split_ifs at h ⊢ <;> exact ok_then h u
theorem mate_origin (F : Firm k g s σ) (o : origins s₀ = origins s) {j b} (e : x.peerLink s₀ j = some b) : stat (back b) ∈ origins s ∧ b.party = j ∧
    b.nonce = x.bytes j ∧ ∀ b' ∈ origins s, b'.first = b.first → b' = stat (back b) := by
  have m : stat (back b) ∈ origins s := o ▸ List.mem_map_of_mem (List.mem_of_find?_eq_some e)
  have p := List.find?_some e; simp only [decide_eq_true_eq] at p
  exact ⟨m, p.1, p.2.symm, fun b' m' e' => by have := (F.made b' m').2 _ m; rwa [if_pos (show b'.first = (stat (back b)).first from e')] at this⟩
def nonceOf (x : Cut G) (s₀ : Wires G) (j : Party G) : ℕ ⊕ ℕ := (x.peerLink s₀ j).elim (.inr (integer (x.bytes j))) (.inl ·.first)
theorem ok_pairs (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (o : stat l ∈ origins s) (rep : Replied s l.first) {y} (cx : Ctx σ l y)
    (new : ∀ j ∈ targets l, ∀ a, (sh σ).kems[(l.sent j).2]? = some (.inl a) → a ∉ (sh σ).edges.map (·.1.1))
    (src : x.ps.map (·.1.2) = sources l) (len : ∀ z ∈ x.ps, z.2.length = 1568) (st : l.party ∉ fl σ) :
    Ok k g (x.ps.mapM fun ((_, j), ct) => do
      need' (k.K.ct ct)
      (j, ·) <$> down (.sec (.pair (k.host l.party) ct (l.sent j).2 (xOf l j y ct) (yOf l j y ct)))) s σ fun got s' σ' =>
      s' = s ∧ Still k g s σ σ' ∧ got.length = x.ps.length ∧ ∀ p ∈ x.ps.zip got, p.2.1 = p.1.1.2 ∧ Paired' s σ' (stat l) p.1.1.2 y p.1.2 p.2.2 := by
  have M := (i.1.made _ o).1
  obtain ⟨-, nd, iff, -⟩ := k1_seats (l := l) M.ok M.seat
  refine ok_mono (ok_mapM (fun done s' σ' => s' = s ∧ Still k g s σ σ' ∧ (sh σ').kems = (sh σ).kems ∧
      (∀ a ∈ (sh σ').edges.map (·.1.1), a ∈ (sh σ).edges.map (·.1.1) ∨ ∃ p ∈ done, (sh σ).kems[(l.sent p.1.1.2).2]? = some (.inl a)) ∧
      ∀ p ∈ done, p.2.1 = p.1.1.2 ∧ Paired' s σ' (stat l) p.1.1.2 y p.1.2 p.2.2) x.ps ?_ ⟨rfl, .refl i, rfl, fun _ m => .inl m, by simp⟩)
    fun _ _ _ _ r => ⟨r.2.1, r.2.2.1, r.1, r.2.2.2.2.2⟩
  rintro done ⟨⟨f, j⟩, ct⟩ rest _ σ₁ e ⟨rfl, r, ke, ed, pd⟩
  have mz : ((f, j), ct) ∈ x.ps := by simp [e]
  have mj : j ∈ targets l := (iff j).1 (src ▸ List.mem_map_of_mem (f := (·.1.2)) mz)
  have old (p) (m : p ∈ done) : p.1.1.2 ∈ targets l ∧ p.1.1.2 ≠ j := by
    refine ⟨(iff _).1 (src ▸ List.mem_map_of_mem (f := (·.1.2)) (show p.1 ∈ x.ps from e ▸ List.mem_append_left _ (List.mem_map_of_mem m))), ?_⟩
    rw [← src, e, List.map_append, List.nodup_append] at nd
    exact nd.2.2 _ (List.mem_map_of_mem (List.mem_map_of_mem m)) _ (by simp)
  refine ok_need r.inv fun _ => ok_map (ok_mono (ok_pair (o := stat l) fa.openCalm fa.pairCalm ok r.inv o mj (cx.mono r.grows) (len _ mz) rep
    (r.fl ▸ st) fun a u m => ?_) ?_)
  · rw [ke] at u
    rcases ed a m with m | ⟨p, mp, v⟩
    · exact new j mj a u m
    · exact (old p mp).2 (M.own _ (old p mp).1 _ mj (i.1.kems _ _ a v u).1)
  · rintro n _ σ₂ - ⟨rfl, r', p', ke', ed'⟩
    refine ⟨rfl, r.trans r', ke'.trans ke, fun a m => ?_, fun p m => ?_⟩
    · rcases ed' a m with m | m
      · exact (ed a m).imp_right fun ⟨p, mp, v⟩ => ⟨p, List.mem_append_left _ mp, v⟩
      · exact .inr ⟨_, List.mem_append_right _ (List.mem_singleton_self _), ke ▸ m⟩
    · rcases List.mem_append.1 m with m | m
      · exact ⟨(pd p m).1, (pd p m).2.mono r'⟩
      · obtain rfl := List.mem_singleton.1 m; exact ⟨rfl, p'⟩
theorem ok_runs (i : Inv k g s σ) (L : List (Party G)) (keys : Party G → ℕ) (y : Party G → List Bytes) (e : Party G → ℕ ⊕ Bytes)
    (p : ∀ j ∈ L, (sh σ).pairs[keys j]? = some (e j)) :
    Ok k g (L.mapM fun j => (j, ·) <$> down (.sec (.run (keys j) (y j)))) s σ fun out s' σ' => s' = s ∧ Still k g s σ σ' ∧
      ∀ j ∈ L, Ran (sh σ).shownKems (sh σ') (e j) (y j) ((out.lookup j).getD 0) := by
  refine ok_mono (ok_mapM (fun done s' σ' => s' = s ∧ Still k g s σ σ' ∧ (sh σ').shownKems = (sh σ).shownKems ∧ ∀ q ∈ done, q.2.1 = q.1 ∧
      Ran (sh σ).shownKems (sh σ') (e q.1) (y q.1) q.2.2) L ?_ ⟨rfl, .refl i, rfl, by simp⟩) ?_
  · rintro done j rest _ σ₁ eq ⟨rfl, r, ks, pd⟩
    refine ok_map (ok_mono (ok_run r.inv (get_of_prefix r.grows.pairs (p j (by simp [eq])))) ?_)
    rintro n _ σ₂ - ⟨rfl, r', ks', u⟩
    refine ⟨rfl, r.trans r', ks'.trans ks, fun q m => ?_⟩
    rcases List.mem_append.1 m with m | m
    · exact ⟨(pd q m).1, (pd q m).2.mono r'.grows⟩
    · obtain rfl := List.mem_singleton.1 m; exact ⟨rfl, ks ▸ u⟩
  · rintro out _ σ₁ - ⟨len, rfl, r, -, pd⟩
    refine ⟨rfl, r, fun j m => ?_⟩
    obtain ⟨a, b⟩ := lookup_zip id len (fun q m => (pd q m).1) j
    obtain ⟨v, hv⟩ := b (by simpa using m); obtain ⟨z, mz, rfl⟩ := a v hv
    rw [hv]; exact (pd _ mz).2
theorem ok_keyed (fa : Facts) (ok : k.Ok) (i : Inv k g s σ) (o : stat l ∈ origins s) (inh : Inherits s l) (rep : Replied s l.first)
    (new : ∀ j ∈ targets l, ∀ a, (sh σ).kems[(l.sent j).2]? = some (.inl a) → a ∉ (sh σ).edges.map (·.1.1))
    (src : x.ps.map (·.1.2) = sources l) (len : ∀ z ∈ x.ps, z.2.length = 1568) (os : origins s₀ = origins s)
    (st : l.party ∉ fl σ) (fw : s₀.fallen = fl σ) :
    Ok k g (l.keyed k x s₀) s σ fun l' s' σ' => s' = s ∧ Still k g s σ σ' ∧
      l' = { l with keys := l'.keys, runs := l'.runs, apart := l'.apart } ∧ Inherits s l' ∧
      (∀ r : Broadcast G, (∀ j, r.nonces j = nonceOf x s₀ j) → Keys s σ' l' r) ∧ (∀ j ∈ others l', j ∈ fl σ' → KeysLost s σ' l' j) ∧
      ∀ j ∈ l'.apart, j ∈ fl σ' ∨ l.task matches .keygen _ := by
  have M := (i.1.made _ o).1
  obtain ⟨-, nd, iff, sub⟩ := k1_seats (l := l) M.ok M.seat
  unfold Link.keyed
  refine ok_ite (P := fun y s' σ' => s' = s ∧ Still k g s σ σ' ∧ sh σ' = sh σ ∧ Ctx σ' l y) ?_ ?_
  · unfold Ctx; split_ifs
    exacts [ok_pure fun _ => ⟨rfl, .refl i, rfl, rfl⟩, ok_mono (ok_hash _ _ i) fun _ _ _ _ r => ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1⟩]
  rintro y s σ₁ - ⟨rfl, r₁, e₁, cx⟩
  refine ok_need r₁.inv fun whole => ?_
  refine ok_then (ok_pairs fa ok r₁.inv o rep cx (e₁ ▸ new) src len (r₁.fl ▸ st)) ?_
  rintro got s σ₂ x₂ ⟨rfl, r₂, gl, pd⟩
  have f₂ : fl σ₂ = fl σ := r₂.fl.trans r₁.fl
  have look (j) := lookup_zip (·.1.2) gl (fun p m => (pd p m).1) j
  have made (j) (m : j ∈ targets l) : ∃ f ct, ((f, j), ct) ∈ x.ps ∧ Paired' s σ₂ (stat l) j y ct ((got.lookup j).getD (l.keys j)) := by
    obtain ⟨v, hv⟩ := (look j).2 (src ▸ (iff j).2 m); obtain ⟨⟨⟨f, _⟩, ct⟩, mz, rfl⟩ := (look j).1 v hv
    exact ⟨f, ct, (List.of_mem_zip mz).1, hv ▸ (pd _ mz).2⟩
  have kept (j) (m : j ∉ targets l) : (got.lookup j).getD (l.keys j) = l.keys j := by
    rcases hv : got.lookup j with _ | v; · rfl
    obtain ⟨z, mz, rfl⟩ := (look j).1 v hv
    exact (m ((iff _).1 (src ▸ List.mem_map_of_mem (f := (·.1.2)) (List.of_mem_zip mz).1))).elim
  have kind (j) (m : j ∈ others l) : ∃ e, (sh σ₂).pairs[(got.lookup j).getD (l.keys j)]? = some e ∧ (∀ c, e = .inl c → Belongs s σ₂ c l.party j) ∧
      (j ∉ fl σ₂ → e.isLeft) := by
    by_cases t : j ∈ targets l
    · obtain ⟨f, ct, -, p⟩ := made j t; unfold Paired' at p; split_ifs at p with c
      · obtain ⟨b, p⟩ := p; exact ⟨_, p, nofun, fun n => (n c).elim⟩
      · obtain ⟨c', a, p1, p2, -⟩ := p; exact ⟨_, p1, fun _ e => Sum.inl.inj e ▸ p2, fun _ => rfl⟩
    · rw [kept j t]; exact fa.inherited G k g _ σ₂ ok r₂.inv.1 x₂ l o inh j m t
  refine ok_then (ok_runs r₂.inv _ (fun j => (got.lookup j).getD (l.keys j)) _
    (fun j => ((sh σ₂).pairs[(got.lookup j).getD (l.keys j)]?).getD (.inr [])) fun j m => ?_) ?_
  · obtain ⟨_, u, -⟩ := kind j (partners_sub M.ok m); rw [u]; rfl
  rintro runs s σ₃ - ⟨rfl, r₃, rd⟩
  have f₃ : fl σ₃ = fl σ := r₃.fl.trans f₂
  have chg {j} (m : j ∈ (x.ps.filter fun z => decide (¬ ∃ b ∈ x.peerLink s₀ z.1.2, b.parts = l.parts ∧ (b.sent l.party).1 = z.2)).map (·.1.2)) :
      j ∈ targets l := by
    obtain ⟨z, mz, rfl⟩ := List.mem_map.1 m
    exact (iff _).1 (src ▸ List.mem_map_of_mem (f := (·.1.2)) (List.mem_of_mem_filter mz))
  have lost (L : Link G) (e1 : L = { l with keys := fun j => (got.lookup j).getD (l.keys j), runs := fun j => (runs.lookup j).getD 0, apart := L.apart })
      (j) (m : j ∈ others l) (c : j ∈ fl σ₃) (a : j ∈ L.apart) : KeysLost s σ₃ L j := by
    obtain ⟨e, u, bl, -⟩ := kind j m
    rw [e1]
    refine ⟨c, a, ⟨e, get_of_prefix r₃.grows.pairs u, fun c' v => (bl c' v).mono r₃.grows⟩, fun p => ?_⟩
    have := rd j p; rw [u] at this; unfold runOf; rw [if_pos p]
    exact this.2 fun c' v => ((bl c' v).shown r₂.inv.1).2 (.inr (r₃.fl ▸ c))
  have down' (j) (m : j ∈ others l) (c : j ∈ fl σ₃) : j ∈ l.others.filter (· ∈ s₀.fallen) :=
    List.mem_filter.2 ⟨m, decide_eq_true (by rw [fw, ← f₃]; exact c)⟩
  refine ok_pure fun _ => ⟨rfl, (r₁.trans r₂).trans r₃, rfl, fun j m t => by simpa only [kept j t] using inh j m t,
    fun r hr => ⟨fun j m => ?_, fun j m => ?_⟩, fun j m c => lost _ rfl j m c (List.mem_append_right _ (down' j m c)), fun j m => ?_⟩
  · rcases List.mem_append.1 m with m | m
    exacts [(sub j (chg m)).1, List.mem_of_mem_filter m]
  swap
  · rcases List.mem_append.1 m with m | m
    · rcases whole with w | w
      · rcases (sub j (chg m)).2 with v | v | v
        exacts [.inr v, by simp [w] at v, by simp [w] at v]
      · exact .inl (by rw [f₃, ← fw]; exact w j m)
    · exact .inl (by rw [f₃, ← fw]; exact of_decide_eq_true (List.mem_filter.1 m).2)
  by_cases c : j ∈ fl σ₃
  · exact .inl (lost _ rfl j m c (List.mem_append_right _ (down' j m c)))
  have nf : j ∉ l.others.filter (· ∈ s₀.fallen) := fun v => c (by rw [f₃, ← fw]; exact of_decide_eq_true (List.mem_filter.1 v).2)
  obtain ⟨e, u, bl, lf⟩ := kind j m
  obtain ⟨c', rfl⟩ := Sum.isLeft_iff.1 (lf (r₃.fl ▸ c))
  replace bl := bl c' rfl
  refine .inr ⟨c', get_of_prefix r₃.grows.pairs u, bl.mono r₃.grows, fun t => ?_, fun t v => (List.mem_append.1 v).elim (fun v => t (chg v)) nf, fun p => ?_⟩
  swap
  · have := rd j p; rw [u] at this; unfold runOf; rw [if_pos p]
    exact this.1 c' rfl fun v => ((bl.shown r₂.inv.1).1 v).elim (fun w => st (f₂ ▸ w)) fun w => c (r₃.fl ▸ w)
  obtain ⟨f, ct, mz, p⟩ := made j t
  have p := p.mono r₃; rw [Paired', if_neg c] at p
  obtain ⟨c₁, a, p1, -, p3, p4⟩ := p
  obtain rfl : c₁ = c' := Sum.inl.inj (Option.some.inj (p1.symm.trans (get_of_prefix r₃.grows.pairs u)))
  have ap : (∃ b ∈ x.peerLink s₀ j, b.parts = l.parts ∧ (b.sent l.party).1 = ct) ↔
      ∃ b ∈ origins s, r.nonces j = .inl b.first ∧ b.party = j ∧ b.parts = l.parts ∧ (b.sent l.party).1 = ct := by
    rw [hr j, nonceOf]
    rcases e : x.peerLink s₀ j with _ | b
    · simp
    · obtain ⟨m1, m2, -, m4⟩ := mate_origin r₃.inv.1 os e
      refine ⟨fun ⟨_, w, v⟩ => by cases w; exact ⟨_, m1, rfl, m2, v⟩, fun ⟨b', mb, w, _, v⟩ => ⟨b, rfl, ?_⟩⟩
      rwa [m4 b' mb (Sum.inl.inj w).symm] at v
  have mem : j ∈ (x.ps.filter fun z => decide (¬ ∃ b ∈ x.peerLink s₀ z.1.2, b.parts = l.parts ∧ (b.sent l.party).1 = z.2)).map (·.1.2) ++
      l.others.filter (· ∈ s₀.fallen) ↔ ¬ ∃ b ∈ x.peerLink s₀ j, b.parts = l.parts ∧ (b.sent l.party).1 = ct := by
    refine ⟨fun m => ?_, fun n => List.mem_append_left _ (List.mem_map.2 ⟨_, List.mem_filter.2 ⟨mz, decide_eq_true n⟩, rfl⟩)⟩
    obtain ⟨z, mz', e⟩ := List.mem_map.1 ((List.mem_append.1 m).resolve_right nf); obtain ⟨m1, m2⟩ := List.mem_filter.1 mz'
    obtain rfl : z = ((f, j), ct) := List.inj_on_of_nodup_map (src ▸ nd) m1 mz e
    exact of_decide_eq_true m2
  refine ⟨y, ct, a, (cx.mono r₂.grows).mono r₃.grows, len _ mz, p3, p4.imp_left fun w => ⟨w.1, w.2.imp fun b v => ⟨v.1, fun n => v.2 ?_⟩⟩,
    mem.trans (not_congr ap)⟩
  obtain ⟨b', mb, -, w⟩ := ap.1 (not_not.1 (mt mem.2 n)); exact ⟨b', mb, w⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
