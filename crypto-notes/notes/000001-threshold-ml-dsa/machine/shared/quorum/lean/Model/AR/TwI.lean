import Model.AR.TwA
namespace E2E.AR
open Lean.Grind MM MM.Pg Fields Classical Skel E2E E2E.RO
variable {K : Kem1} {c : Cx} {s : RWorld K} {x : SB K} {R : Par}
attribute [local irreducible] keygen keygenShape

theorem tw_mem_hon {l : List Id} {i : Id} : i ∈ R.hon l ↔ i ∈ l ∧ R.C i = false := by simp [Par.hon]
theorem tw_hon_len (ok : R.Ok) : R.f + 1 ≤ (R.hon R.S).length := by
  have h := MM.Share.honest_ge (nodup_of_ltL ok.S_sorted) ok.S_cor ok.S_len
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  congr 1
  refine List.filter_congr fun i hi => ?_
  have := ok.S_old i hi
  cases hc : R.C i <;> simp [Par.cOld, Par.cor, hc, this]
theorem tw_hon_exists (ok : R.Ok) : ∃ i, i ∈ R.hon R.S := List.exists_mem_of_length_pos (by have := tw_hon_len ok; omega)
theorem tw_hon_lenN (ok : R.Ok) (k : R.kind = .reshare) : R.f' + 1 ≤ (R.hon R.N).length := by
  have n := ok.N_ok k
  have h := MM.Share.honest_ge (nodup_of_ltL n.2.1) n.2.2.2.2 n.2.2.2.1
  refine Nat.le_trans h (Nat.le_of_eq ?_)
  congr 1
  refine List.filter_congr fun i hi => ?_
  have := n.2.2.1 i hi
  cases hc : R.C i <;> simp [Par.cNew, Par.cor, hc, this]
theorem fit_ext {F : Type} [Field F] {pt : Id → F} {G : List Id} {f : Nat} (ok : f + 1 ≤ (R.hon G).length) (hd : Distinct pt G)
    {e e' : Id → List F} {n : Nat}
    (h : FitAll pt f G e 0 n) (h' : FitAll pt f G e' 0 n) (he : ∀ j ∈ R.hon G, e j = e' j) {j : Id} (hj : j ∈ G)
    (l : (e j).length = n) (l' : (e' j).length = n) : e j = e' j := by
  refine List.ext_getElem (l.trans l'.symm) fun t a a' => ?_
  obtain ⟨g, g1, g2⟩ := h t (Nat.zero_le _) (l ▸ a); obtain ⟨g', f1, f2⟩ := h' t (Nat.zero_le _) (l ▸ a)
  have eq := g1.eq_of_pts f1 (hd.filter _) ok (fun i hi => by
    have hi' := (tw_mem_hon.1 hi).1
    rw [← g2 i hi', ← f2 i hi']; dsimp only; rw [he i hi]) (pt j)
  have := (g2 j hj).trans (eq.trans (f2 j hj).symm)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem a, List.getElem?_eq_getElem a'] using this
theorem fitV_ext' {G : List Id} {f : Nat} (ok : f + 1 ≤ (R.hon G).length) (nd : G.Nodup)
    (sd : (∀ i ∈ G, i.val < 128) ∨ ∀ i ∈ G, 128 ≤ i.val) {e e' : Id → Vec} {len : Nat × Nat} (h : FitV f G e len) (h' : FitV f G e' len)
    (he : ∀ j ∈ R.hon G, e j = e' j) (l : ∀ j ∈ G, (e j).Len len) (l' : ∀ j ∈ G, (e' j).Len len) : ∀ j ∈ G, e j = e' j := by
  intro j hj
  have a := fit_ext ok (placePt_distinct (by decide) nd sd) h.1 h'.1 (fun j b => by rw [he j b]) hj (l j hj).1 (l' j hj).1
  have b := fit_ext ok (placePt_distinct (by decide) nd sd) h.2 h'.2 (fun j b => by rw [he j b]) hj (l j hj).2 (l' j hj).2
  cases h1 : e j; cases h2 : e' j
  rw [h1, h2] at a b; dsimp only at a b; rw [a, b]
theorem fitV_ext (ok : R.Ok) {e e' : Id → Vec} {len : Nat × Nat} (h : FitV R.f R.S e len) (h' : FitV R.f R.S e' len)
    (he : ∀ j ∈ R.hon R.S, e j = e' j) (l : ∀ j ∈ R.S, (e j).Len len) (l' : ∀ j ∈ R.S, (e' j).Len len) : ∀ j ∈ R.S, e j = e' j :=
  fitV_ext' (tw_hon_len ok) (nodup_of_ltL ok.S_sorted) (.inl ok.S_old) h h' he l l'
theorem fitV_extN (ok : R.Ok) (k : R.kind = .reshare) {e e' : Id → Vec} {len : Nat × Nat} (h : FitV R.f' R.N e len)
    (h' : FitV R.f' R.N e' len) (he : ∀ j ∈ R.hon R.N, e j = e' j) (l : ∀ j ∈ R.N, (e j).Len len) (l' : ∀ j ∈ R.N, (e' j).Len len) :
    ∀ j ∈ R.N, e j = e' j := fitV_ext' (tw_hon_lenN ok k) (nodup_of_ltL (ok.N_ok k).2.1) (.inr (ok.N_ok k).2.2.1) h h' he l l'
theorem common_ext {a a' : Common} (h1 : a.sum = a'.sum) (h2 : a.ents = a'.ents) (h3 : a.word = a'.word) (h4 : a.aux = a'.aux) : a = a' := by
  cases a; cases a'; dsimp only at *; subst_vars; rfl

section
variable {U : Setup} {s' : RWorld K} {hd : Head} {rid th th' : Y}
theorem Doom.not_borneA (d : Doom U s) : ¬ AX.BorneA U s := fun b =>
  let ⟨hd, rid, L, k, o, u, n⟩ := d; let ⟨i, hi, l⟩ := b hd rid L k o u; n i hi l
theorem Opens.mono (o : Opens U s hd rid) (h : ∀ e ∈ s.log, e ∈ s'.log) : Opens U s' hd rid :=
  ⟨o.1, o.2.imp (fun ⟨r, t, a⟩ => ⟨r, t, fun i hi => h _ (a i hi)⟩) fun a i hi => h _ (a i hi)⟩
theorem Doom.mono (d : Doom U s) (h : ∀ e ∈ s.log, e ∈ s'.log) : Doom U s' :=
  let ⟨hd, rid, L, k, o, u, n⟩ := d
  ⟨hd, rid, L, k, Opens.mono o h, u, fun i hi l => n i hi ⟨fun _ _ _ _ _ a b => l.1 _ _ _ _ _ (h _ a) (h _ b),
    fun _ _ _ a b => l.2.1 _ _ _ (h _ a) (h _ b), fun _ _ _ a b => l.2.2 _ _ _ (h _ a) (h _ b)⟩⟩
theorem doom_line {r : Nat} (ok : (U.par hd).Ok) (u : Supports U hd (whole U hd)) (o : Opens U s hd rid) (ne : th ≠ th') (h : ∀ i ∈ bearers U hd, .tagged hd rid i r th ∈ s.log)
    (h' : ∀ i ∈ bearers U hd, .tagged hd rid i r th' ∈ s.log) : Doom U s :=
  ⟨hd, rid, _, ok, o, u, fun i hi l => ne (l.1 _ _ _ _ _ (h i hi) (h' i hi))⟩
theorem doom_burn (u : Supports U hd (whole U hd)) (ok : (U.par hd).Ok) (hne : (U.par hd).hon (U.par hd).places ≠ [])
    (h : ∀ i ∈ bearers U hd, .tagged hd rid i ((U.par hd).k + 8) th ∈ s.log)
    (h' : ∀ i ∈ (U.par hd).hon (U.par hd).places, .failed hd rid i ∈ s.log) : Doom U s :=
  ⟨hd, rid, _, ok, ⟨hne, .inr h'⟩, u, fun i hi l => l.2.1 _ _ _ (h' i (bearers_hon ok hi)) (h i hi)⟩
theorem doom_phase {a : Nat} {L} (ok : (U.par hd).Ok) (o : Opens U s hd rid) (u : Supports U hd L) (ne : th ≠ th')
    (h : ∀ i ∈ (U.par hd).hon L, .started rid i a th ∈ s.log ∧ .started rid i a th' ∈ s.log) : Doom U s :=
  ⟨hd, rid, L, ok, o, u, fun i hi l => ne (l.2.2 _ _ _ (h i hi).1 (h i hi).2)⟩
end

theorem two_hon {l : List Id} {f : Nat} (nd : l.Nodup) (h : f + 1 ≤ (R.hon l).length) (f1 : 1 ≤ f) (i : Id) :
    ∃ j ∈ l, j ≠ i ∧ R.C j = false := by
  have n : (R.hon l).Nodup := nd.filter _
  match e : R.hon l, h, n with
  | a :: b :: _, _, n =>
    have ha := tw_mem_hon.1 (show a ∈ R.hon l by rw [e]; exact List.mem_cons_self)
    have hb := tw_mem_hon.1 (show b ∈ R.hon l by rw [e]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    by_cases q : a = i
    · exact ⟨b, hb.1, fun w => (List.nodup_cons.1 n).1 (by rw [q, w]; exact List.mem_cons_self), hb.2⟩
    · exact ⟨a, ha.1, q, ha.2⟩
  | [_], h, _ => simp at h; omega
  | [], h, _ => simp at h
theorem f_pos (U : Setup) (d : Nat) : 1 ≤ (U.com d).f := by have := (U.fit d).1; unfold Cmt.f; omega
/-- Another honest holder, and an honest peer in each round. -/
theorem hon_mate {U : Setup} {hd : Head} (ok : (U.par hd).Ok) (i : Id) : ∃ j ∈ (U.par hd).S, j ≠ i ∧ (U.par hd).C j = false :=
  two_hon (nodup_of_ltL ok.S_sorted) (tw_hon_len ok) (f_pos U _) i
theorem hon_peer {U : Setup} {hd : Head} (ok : (U.par hd).Ok) (i : Id) (r : Nat) : ∃ j ∈ peers U hd i r, (U.par hd).C j = false := by
  unfold peers listed
  by_cases w : hd.kind = .reshare ∧ r = 7
  · obtain ⟨j, a, b, d⟩ := two_hon (nodup_of_ltL (ok.N_ok w.1).2.1) (tw_hon_lenN ok w.1) (f_pos U _) i
    exact ⟨j, List.mem_filter.2 ⟨by rw [if_pos w]; exact a, by simpa using b⟩, d⟩
  · obtain ⟨j, a, b, d⟩ := hon_mate ok i
    refine ⟨j, List.mem_filter.2 ⟨?_, by simpa using b⟩, d⟩
    rw [if_neg w]; split
    · exact a
    · exact List.mem_append_left _ a

def Vl (v v' : Vec) : Prop := v.p.length = v'.p.length ∧ v.q.length = v'.q.length
def Lk (m m' : Msg) : Prop :=
  Vl m.sum m'.sum ∧ Vl m.ent m'.ent ∧ Vl m.tell m'.tell ∧ Vl m.give m'.give ∧ ∀ j, Vl (m.plain j) (m'.plain j) ∧ Vl (m.kept j) (m'.kept j)
theorem Vl.rfl' (v : Vec) : Vl v v := ⟨rfl, rfl⟩
theorem Lk.shape {m m' : Msg} (h : Lk m m') {t t' : List (Id × Bytes)} (e : t.map (·.2.length) = t'.map (·.2.length)) :
    Inner.shape (m, t) = Inner.shape (m', t') := by
  obtain ⟨a, b, d, g, f⟩ := h
  unfold Inner.shape
  simp only [a.1, a.2, b.1, b.2, d.1, d.2, g.1, g.2, fun j => (f j).1.1, fun j => (f j).1.2, fun j => (f j).2.1, fun j => (f j).2.2, e]
theorem lk_sum {v v' : Vec} (h : Vl v v') : Lk { sum := v } { sum := v' } := ⟨h, .rfl' _, .rfl' _, .rfl' _, fun _ => ⟨.rfl' _, .rfl' _⟩⟩
theorem lk_ent {v v' : Vec} (h : Vl v v') : Lk { ent := v } { ent := v' } := ⟨.rfl' _, h, .rfl' _, .rfl' _, fun _ => ⟨.rfl' _, .rfl' _⟩⟩
theorem rel_ite {α : Type} (r : α → α → Prop) {p : Prop} {d : Decidable p} {a a' b b' : α} (h : r a a') (h' : r b b') :
    r (@ite _ p d a b) (@ite _ p d a' b') := by
  by_cases e : p
  · rw [if_pos e, if_pos e]; exact h
  · rw [if_neg e, if_neg e]; exact h'
theorem tw_len_tab {α : Type} (n : Nat) (g : Nat → α) : (tab n g).length = n := by simp [tab]
theorem tw_len_pad {F : Type} [Field F] (st l G i) (v : List F) : (addPad st l G i v).length = v.length := by simp [addPad]
theorem tw_len_coords {F E : Type} [Field F] [Field E] (X : MM.Ext F E) (e : E) : (coords X e).length = X.dim := tw_len_tab _ _
theorem tw_len_piece {F : Type} [Field F] (pt : Id → F) (st st' k n i j) :
    (R.piece pt st k n i j).length = (R.piece pt st' k n i j).length := by
  unfold Par.piece; split
  · rw [tw_len_tab, tw_len_tab]
  · rfl
theorem lk_deal (v v' : View) (i : Id) : Lk (R.dealMsg v i) (R.dealMsg v' i) :=
  ⟨.rfl' _, .rfl' _, .rfl' _, .rfl' _, fun _ => ⟨⟨tw_len_piece .., tw_len_piece ..⟩, ⟨tw_len_piece .., tw_len_piece ..⟩⟩⟩
theorem len_flat {α β : Type} (l : List α) (f g : α → List β) (h : ∀ a, (f a).length = (g a).length) :
    (l.flatMap f).length = (l.flatMap g).length := by
  simp only [List.length_flatMap, h]
theorem len_corrs {F : Type} [Field F] (pt : Id → F) (G dg wd cnt st st' i) :
    (corrs pt G dg wd cnt st i).length = (corrs pt G dg wd cnt st' i).length :=
  len_flat _ _ _ fun _ => by rw [List.length_map, List.length_map]
section
attribute [local irreducible] Par.task Par.lay Par.opening
theorem lk_sendP (R : Par) (v v' : View) (i : Id) (tr : List Reply) : Lk (R.sendP v i tr) (R.sendP v' i tr) := by
  have e : Lk {} {} := ⟨.rfl' _, .rfl' _, .rfl' _, .rfl' _, fun _ => ⟨.rfl' _, .rfl' _⟩⟩
  have ft : ∀ cs a b d a' b' d', (R.foldTerm cs i a b d).length = (R.foldTerm cs i a' b' d').length := fun _ _ _ _ _ _ _ => by
    unfold Par.foldTerm; simp only [tw_len_coords]
  unfold Par.sendP
  refine rel_ite Lk ⟨.rfl' _, .rfl' _, .rfl' _, ⟨?_, ?_⟩, fun _ => ⟨.rfl' _, .rfl' _⟩⟩ (rel_ite Lk ⟨rel_ite Vl ⟨?_, rfl⟩ (.rfl' _), .rfl' _,
    rel_ite Vl ⟨rfl, ?_⟩ (rel_ite Vl ⟨?_, ?_⟩ (.rfl' _)), ⟨?_, rfl⟩, fun _ => ⟨.rfl' _, .rfl' _⟩⟩ (rel_ite Lk (lk_sum ⟨?_, rfl⟩)
    (rel_ite Lk (lk_sum ⟨?_, rfl⟩) (rel_ite Lk (lk_ent ⟨?_, ?_⟩) (rel_ite Lk e (rel_ite Lk (lk_ent ⟨?_, ?_⟩)
      (rel_ite Lk (lk_ent ⟨?_, rfl⟩) (rel_ite Lk (lk_ent ⟨?_, rfl⟩) e))))))))
  · unfold Par.pDeal; simp only [List.length_append]
    rw [len_corrs _ _ _ _ _ _ (v'.s.p (.point false)), len_corrs _ _ _ _ _ (v.s.p (.point true)) (v'.s.p (.point true))]
    exact congrArg _ (len_flat _ _ _ fun _ => by simp only [tw_len_tab])
  · exact len_corrs ..
  · simp only [tw_len_pad, tw_len_tab]
  · simp only [tw_len_tab]
  · simp only [tw_len_tab]
  · simp only [tw_len_tab]
  · unfold Par.gives; simp only [tw_len_tab]
  · simp only [tw_len_pad]; exact len_flat _ _ _ fun _ => ft ..
  · simp only [tw_len_pad]; exact len_flat _ _ _ fun _ => ft ..
  · unfold Par.gateP; dsimp only; split <;> simp only [List.length_append, tw_len_coords]
  · unfold Par.gateP; dsimp only; split <;> simp only [tw_len_coords]
  · simp only [List.length_append, tw_len_tab]
  · simp only [tw_len_tab]
  · simp only [tw_len_tab]
  · simp only [tw_len_tab]
end
theorem lk_send (R : Par) (v v' : View) (k k' : Vec) (i : Id) (tr : List Reply) : Lk (R.send v k i tr) (R.send v' k' i tr) := by
  have e : Lk {} {} := ⟨.rfl' _, .rfl' _, .rfl' _, .rfl' _, fun _ => ⟨.rfl' _, .rfl' _⟩⟩
  unfold Par.send
  refine rel_ite Lk ?_ (rel_ite Lk (lk_sendP ..) ?_)
  · unfold Par.sendR
    refine rel_ite Lk (lk_ent (rel_ite Vl ?_ ?_)) (rel_ite Lk e (rel_ite Lk (lk_deal ..) (rel_ite Lk (lk_sum ?_) (rel_ite Lk (lk_ent ?_) e))))
    all_goals constructor <;> simp only [tw_len_coords, tw_len_pad, tw_len_tab]
  · unfold Par.sendKB
    refine rel_ite Lk (lk_deal ..) (rel_ite Lk (lk_ent ⟨?_, ?_⟩) (rel_ite Lk ⟨rel_ite Vl ⟨?_, rfl⟩ (.rfl' _), .rfl' _,
      rel_ite Vl (rel_ite Vl ⟨rfl, ?_⟩ (rel_ite Vl ?_ (.rfl' _))) (.rfl' _), .rfl' _, fun _ => ⟨.rfl' _, .rfl' _⟩⟩ (rel_ite Lk e
      (rel_ite Lk (lk_ent ⟨?_, ?_⟩) (rel_ite Lk (lk_sum ⟨?_, rfl⟩) (rel_ite Lk (lk_ent ⟨?_, rfl⟩) (rel_ite Lk (lk_sum ⟨?_, rfl⟩)
        (rel_ite Lk (lk_ent ⟨?_, rfl⟩) e))))))))
    · unfold Par.gate; dsimp only; split <;> simp only [List.length_append, tw_len_coords]
    · unfold Par.gate; simp only [tw_len_coords]
    · unfold Par.reveal; simp only [tw_len_pad, List.length_map]
    · unfold Par.rounding; simp only [tw_len_tab]
    · unfold Par.audit; constructor <;> simp only [tw_len_tab, List.length_map]
    · simp only [tw_len_coords]
    · simp only [tw_len_tab]
    · simp only [tw_len_pad]; exact len_flat _ _ _ fun _ => by simp only [tw_len_coords]
    · simp only [tw_len_coords]
    · simp only [tw_len_pad]; exact len_flat _ _ _ fun _ => by simp only [tw_len_coords]
    · simp only [tw_len_coords]
theorem shape_send (R : Par) (v v' : View) (k k' : Vec) (i : Id) (tr : List Reply) (t t' : List (Id × Bytes))
    (h : t.map (·.2.length) = t'.map (·.2.length)) :
    Inner.shape ({ R.send v k i tr with seeds := [] }, t) = Inner.shape (R.send v' k' i tr, t') :=
  Lk.shape (m := { R.send v k i tr with seeds := [] }) (lk_send R v v' k k' i tr) h
theorem seeds_nil (R : Par) (v v' : View) (k k' : Vec) (i : Id) (tr : List Reply) (h : (R.send v k i tr).seeds = []) :
    (R.send v' k' i tr).seeds = [] := by
  rcases send_seeds (R := R) (i := i) (v := v') k' tr with e | ⟨e1, e2, e3, e4, _⟩
  · exact e
  · have : (R.send v k i tr).seeds = (audOf R (tr.map (·.com))).map v.blk := by
      unfold Par.send audOf; rw [if_neg (by rw [e1]; decide)]
      by_cases p : R.pk
      · rw [if_pos p, if_pos p]; unfold Par.sendP; dsimp only
        rw [if_neg (by omega), if_pos (by omega)]
        dsimp only; exact if_pos ⟨e3, e2⟩
      rw [if_neg p, if_neg p]; unfold Par.sendKB; dsimp only
      have k9 := k_batchL e1
      rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
      dsimp only; exact if_pos ⟨e1, e3, e2⟩
    rw [h] at this; rw [e4, List.map_eq_nil_iff.1 this.symm]; rfl
theorem audited_send {P : RProc K} (R : Par) (v v' : View) (k k' : Vec) (tr tr' : List Reply) :
    audited R P (R.send v k P.i tr) tr' = audited R (eraseP P) (R.send v' k' P.i tr) tr' := by
  unfold audited
  by_cases e : (R.send v k P.i tr).seeds = []
  · rw [if_pos e, if_pos (seeds_nil R v v' k k' _ _ e)]
  · rw [if_neg e, if_neg fun q => e (seeds_nil R v' v k' k _ _ q)]; rfl
theorem shape_ent {v v' : Vec} {t t' : List (Id × Bytes)} (hp : v.p.length = v'.p.length) (hq : v.q.length = v'.q.length)
    (h : t.map (·.2.length) = t'.map (·.2.length)) : Inner.shape ({ ent := v }, t) = Inner.shape ({ ent := v' }, t') := (lk_ent ⟨hp, hq⟩).shape h
theorem shape_sum {v v' : Vec} {t t' : List (Id × Bytes)} (hp : v.p.length = v'.p.length) (hq : v.q.length = v'.q.length)
    (h : t.map (·.2.length) = t'.map (·.2.length)) : Inner.shape ({ sum := v }, t) = Inner.shape ({ sum := v' }, t') := (lk_sum ⟨hp, hq⟩).shape h
theorem TagsOf.holder {P : RProc K} {b : ISt K} {th tl v tg} (t : TagsOf c.U b P th tl v tg) :
    tg.map (·.2.length) = (tl.map fun x => (x.2, List.replicate 32 0)).map (·.2.length) := by
  apply List.ext_getElem (by simp [t.1])
  intro n h1 h2
  have l1 : n < tg.length := by simpa using h1
  have l2 : n < tl.length := t.1 ▸ l1
  obtain ⟨q, _, e⟩ := t.2 (tl[n], tg[n]) (List.mem_iff_getElem.2 ⟨n, by simp; omega, by simp⟩)
  simp only at e
  simp [e, Big.take, tab]

end E2E.AR
