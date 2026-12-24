import Rime.Estimates.Repair.Proof.MoveKemOther
import Rime.Estimates.Repair.Proof.MoveKemPub
import Rime.Estimates.Repair.Proof.MoveKemStepF
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Kem
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
open Rime.Estimates.Repair.Still.Keygen (Cell Below Low)
variable {G : Setting} {T : Signer G} {α β : Type} [M : Caps] (c : Win)
theorem GoodF.movedG {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {z : Spot G}
    (h : Moved s z) : ∃ gid, Shaped z = some gid ∧ gid ∈ s.near.map (·.1) := by
  rcases h with ⟨l, hl, rfl⟩ | ⟨d, hd, rfl⟩
  · exact ⟨_, shaped_kem (g.pairs l hl).2, (g.pairs l hl).1⟩
  · exact ⟨_, shaped_coin (g.gifts d hd).2.1 (g.gifts d hd).2.2.1, (g.gifts d hd).1⟩
theorem couple_ofF {x : Call T} {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T)) (B : Tab (V5 T))
    (hl : s.lost = false) (p : Mid T (x.Reply × Over G)) (e : lastAct x s = up p) (hp : act 2 x s = p)
    (core : LC law3 law5 (p.serve down t) A ((p.serve down t).via emb) B fun r A₁ r' B₁ => r = r' ∧
      (∀ o, A₁ (.inr o) = B₁ (.inl (.inr o))) ∧ (r.1.2.lost = false → GoodF r.1.2 b.1 A₁ B₁)) :
    CoupleF c x ((s, t), A) (((s, t), b), B) := by
  unfold CoupleF; dsimp only
  erw [host_live hl, hostL_live false c hl, e, serve_up, Functor.map_map, hp]
  exact core.map fun r A₁ r' B₁ ⟨e1, ho, hg⟩ => by subst e1; exact ⟨rfl, rfl, ho, hg⟩
omit M in
theorem calls_labourF (s : Over G) (h : Home G) (gid : Dig) (y : Work G) (mark : Spot G → Bool)
    (fr : ∀ k u, mark (.fresh k u) = false) (hmend : ∀ y', y = .mend y' → mark (.mend h gid y') = false) :
    Law.Calls (midMark mark) (labour (T := T) 1 s h gid y) 0 := by
  cases y with
  | mend y' => exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [midMark, hmend y' rfl])) fun _ => trivial
  | shut j secret =>
    refine calls_add (n := 0) (m := 0) ?_ fun _ => trivial
    exact calls_add (n := 0) (m := 0) (calls_call _ (by simp [midMark, fr])) fun _ =>
      calls_add (n := 0) (m := 0) (calls_call _ (by simp [midMark, fr])) fun _ => trivial
  | unshut j b tail => exact calls_add (n := 0) (m := 0) (calls_unshutP mark fr ..) fun _ => trivial
omit M in
theorem sent_labourF (s : Over G) (h : Home G) (gid : Dig) (y : Work G) :
    Leaves (fun r => r.2.sent = s.sent) (labour (T := T) 1 s h gid y) := by
  cases y with
  | mend y' => exact leaves_map _ fun _ => rfl
  | shut j secret =>
    refine leaves_bind (P := fun r : (Dig × B (32 * G.width)) × Over G => r.2.sent = s.sent) ?_ fun _ h => h
    exact leaves_bind (leaves_true _) fun _ _ => leaves_bind (leaves_true _) fun _ _ => rfl
  | unshut j b tail => exact leaves_map _ fun _ => rfl
theorem labour_coreF {s : Over G} {b : Bk G × Unit} {A A₁ : Tab (V3 T)} {B B₁ : Tab (V5 T)} (g : GoodF s b.1 A B)
    (ha : ∀ z, markF z = false → A₁ z = B₁ (.inl z)) (hb : ∀ z, markF z = true → A₁ z = A z ∧ B₁ (.inl z) = B (.inl z))
    (hw : ∀ w, B₁ (.inr w) = B (.inr w)) (aw : List (Description G)) (f' : List Dig) (hf : ∀ g' ∈ s.far, g' ∈ f')
    (hnf : ∀ g' ∈ s.near.map (·.1), g' ∈ f' → g' ∈ s.far) (h : Home G) (gid : Dig) (y : Work G) (t₁ : Still.State T)
    (mark : Spot G → Bool) (fr : ∀ k u, mark (.fresh k u) = false) (hkey : ∀ m, mark (.key m) = true)
    (hmend : ∀ y', y = .mend y' → mark (.mend h gid y') = false)
    (hmark : ∀ sp g', Shaped sp = some g' → g' ∉ f' → mark sp = true) (hmoved : ∀ sp, Moved s sp → mark sp = true) :
    LC law3 law5 ((labour 1 { s with away := aw, far := f' } h gid y).serve down t₁) A₁
      (((labour 1 { s with away := aw, far := f' } h gid y).serve down t₁).via emb) B₁ fun r A₂ r' B₂ => r = r' ∧
      (∀ o, A₂ (.inr o) = B₂ (.inl (.inr o))) ∧ (r.1.2.lost = false → GoodF r.1.2 b.1 A₂ B₂) := by
  have calls := calls_serve_down mark (calls_labourF { s with away := aw, far := f' } h gid y mark fr hmend) t₁
  have lv := leaves_serve (H := down) (leaves_andF (leaves_labour (T := T) { s with away := aw, far := f' } h gid y)
    (sent_labourF (T := T) { s with away := aw, far := f' } h gid y)) t₁
  have mvF : ∀ sp, MovedF s sp → mark sp = true := fun sp hm => hm.elim (hmoved sp) fun ⟨o, _, e⟩ => e ▸ hkey _
  have bk₁ : ∀ sp, mark sp = true → ¬ MovedF s sp → A₁ (.inl sp) = B₁ (.inl (.inl sp)) := fun sp _ hmv => by
    cases e : markF (.inl sp : Z3 T) with
    | false => exact ha _ e
    | true => rw [(hb _ e).1, (hb _ e).2]; exact g.same sp hmv
  refine ((LC.left (μ := Lasting.law) (onSpot mark) _ A₁ B₁ calls fun z hz => ?_).leaves lv).mono
    fun r A₂ r' B₂ ⟨⟨e, ha₂, hb₂, hw₂⟩, ⟨hs₁, hs₂⟩, hsent⟩ => ⟨e, fun o => ha₂ (.inr o) rfl, fun _ => ?_⟩
  · rcases z with sp | o
    · show A₁ (.inl sp) = B₁ (.inl (.inl sp))
      cases e : markF (.inl sp : Z3 T) with
      | false => exact ha _ e
      | true => rw [(hb _ e).1, (hb _ e).2]; exact g.same sp fun hmv => by simp [onSpot, mvF sp hmv] at hz
    · exact ha (.inr o) rfl
  · obtain ⟨kp, kg, ks, kf, kn, kx, knf⟩ := hs₂
    have two : ∀ sp, mark sp = true → markF (.inl sp : Z3 T) = true →
        A₂ (.inl sp) = A (.inl sp) ∧ B₂ (.inl (.inl sp)) = B (.inl (.inl sp)) := fun sp m1 m2 =>
      ⟨(hb₂ (.inl sp) m1).1.trans (hb _ m2).1, (hb₂ (.inl sp) m1).2.trans (hb _ m2).2⟩
    refine g.calm ⟨kp, kg, ks, fun g' h' => kf g' (hf g' h'), kn, kx, fun g' h' h'' => ⟨(knf g' h' h'').1,
      hnf g' (knf g' h' h'').1 (knf g' h' h'').2⟩⟩ hsent (fun sp g' e hn => two sp (hmark sp g' e fun h' => hn (kf g' h'))
        (by simp [markF, e])) (fun sp hmv => (two sp (mvF sp hmv) (g.moved hmv)).1) (fun sp hmv => ?_)
      (fun m => two _ (hkey m) (by simp [markF, isKey])) fun w => (hw₂ w).trans (hw w)
    cases e : mark sp with
    | false => exact ha₂ (.inl sp) e
    | true =>
      show A₂ (.inl sp) = B₂ (.inl (.inl sp))
      rw [(hb₂ (.inl sp) e).1, (hb₂ (.inl sp) e).2]; exact bk₁ sp e hmv
theorem couple_otherF (h : Home G) (w : Abroad G) (y : Work G) {s : Over G} (t : Still.State T) (b : Bk G × Unit)
    (A : Tab (V3 T)) (B : Tab (V5 T)) (hl : s.lost = false) (g : GoodF s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) :
    CoupleF c (.other h w y) ((s, t), A) (((s, t), b), B) := by
  refine couple_ofF c t b A B hl _ (lastAct_up s (fun _ _ _ e => nomatch e) (fun _ _ _ e => nomatch e)
    (fun _ _ _ _ e => nomatch e)) (act_two s (fun _ _ _ e => nomatch e) (fun _ _ _ _ e => nomatch e)) ?_
  show LC law3 law5 ((if _ then _ else _ : Mid T _).serve down t) A (((if _ then _ else _ : Mid T _).serve down t).via emb) B _
  split_ifs with hP
  · rw [Keygen.serve_bind', Hop.via_bind]
    refine (LC.left (μ := Lasting.law) markF _ A B (calls_serve_down (fun sp => (Shaped sp).isSome || isKey sp)
      (calls_textP _ (fun _ _ => rfl) h (calls_gid w)) t) fun z hz => ?_).bind fun r A₁ r' B₁ ⟨e, ha, hb, hw⟩ => ?_
    · rcases z with sp | o
      · exact g.same sp fun hm => by have := g.moved hm; rw [hz] at this; cases this
      · exact ag o
    · subst e
      dsimp only
      split_ifs with hL hF
      · exact .pure ⟨rfl, fun o => ha (.inr o) rfl, fun h => by simp at h⟩
      · have hn : r.1.getD 0 ∉ s.near.map (·.1) := fun h' => hL ⟨le_rfl, hF, h'⟩
        refine labour_coreF g ha hb hw _ _ (fun g' h' => List.mem_cons_of_mem _ h') (fun g' h' h'' => by
            rcases List.mem_cons.1 h'' with e | e
            · exact absurd (e ▸ h') hn
            · exact e) h _ y r.2
          (fun sp => decide (∃ g', Shaped sp = some g' ∧ g' ≠ r.1.getD 0) || isKey sp) (fun _ _ => by simp [Shaped, isKey])
          (fun _ => by simp [isKey]) (fun y' _ => ?_) (fun sp g' e hn' => ?_) (fun sp hmv => ?_)
        · rcases shaped_mend_gid h (r.1.getD 0) y' with e | e <;> simp [e, isKey]
        · simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inl ⟨g', e, fun h' => hn' (h' ▸ List.mem_cons_self ..)⟩
        · obtain ⟨g', e, hg'⟩ := g.movedG hmv
          simp only [Bool.or_eq_true, decide_eq_true_eq]
          exact .inl ⟨g', e, fun h' => hn (h' ▸ hg')⟩
      · have hs' : ∀ j : Party G, Honest j → number j ≠ y.place := by
          rcases w with ⟨z, V, pub⟩ | gid₀
          · exact absurd rfl hF
          · exact hP.2.2.2 rfl
        refine labour_coreF g ha hb hw _ _ (fun _ h' => h') (fun _ _ h'' => h'') h _ y r.2
          (fun sp => (Shaped sp).isSome || isKey sp) (fun _ _ => rfl) (fun _ => by simp [isKey])
          (fun y' e => ?_) (fun sp g' e _ => by simp [e]) (fun sp hmv => ?_)
        · subst e; simp [shaped_mend_seat h _ y' hs', isKey]
        · obtain ⟨g', e, -⟩ := g.movedG hmv; simp [e]
  · exact .pure ⟨rfl, ag, fun _ => g⟩
theorem GoodF.pair {s : Over G} {bk : Bk G} {A : Tab (V3 T)} {B : Tab (V5 T)} (g : GoodF s bk A B) {l₀ : Lab G}
    {pl : List (Lab G)} (hp : addPair s.pairs l₀ = some pl) (hn : l₀.2.1 ∈ s.near.map (·.1)) (hq : Honest l₀.2.2) (v : Dig)
    (hv : B (.inr (.inl l₀)) = none ∨ B (.inr (.inl l₀)) = some v) :
    GoodF { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } (bk.add l₀)
      (update A (.inl (kemCell l₀)) (some v)) (update B (.inr (.inl l₀)) (some v)) := by
  obtain ⟨epl, _⟩ := addPair_some hp
  have mem : ∀ l, l ∈ pl ↔ l ∈ s.pairs ∨ l = l₀ := fun l => by
    rw [epl]; split_ifs with h
    · exact ⟨.inl, fun h' => h'.elim id fun e => e ▸ h⟩
    · simp
  have ml : ∀ z, Moved s z → Moved { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } z :=
    fun z h => h.elim (fun ⟨l, hl, e⟩ => .inl ⟨l, (mem l).2 (.inl hl), e⟩) .inr
  have m0 : MovedF { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } (kemCell l₀) :=
    .inl (.inl ⟨l₀, (mem l₀).2 (.inr rfl), rfl⟩)
  have mlF : ∀ z, MovedF s z → MovedF { s with pairs := pl, shown := (l₀.2.1, l₀.2.2, (G.W.kem.gen v).1, l₀.1) :: s.shown } z :=
    fun z h => h.elim (fun h => .inl (ml z h)) .inr
  have seedv : ∀ x, B (.inr (.inl l₀)) = some x → x = v := fun x h => by
    rcases hv with h' | h' <;> rw [h'] at h <;> simp_all
  refine ⟨?_, fun z hz => ?_, fun l hl => ?_, fun d hd => ?_, fun l hl => ?_, fun l d hn' => ?_, fun e he => ?_, g.nodup,
    fun z gid e hf hm => ?_, fun l hl => ?_, fun d hd => ?_, g.signers, fun y hy => ?_, g.cap, g.giftsNodup, g.disj,
    g.sent.imp fun {o e} ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4, by rw [update_of_ne (by simp [kemCell])]; exact h5⟩,
    fun m hm => by rw [update_of_ne (by simp [kemCell])]; exact g.keyFresh m hm, fun m => by rw [update_of_ne (by simp)]; exact g.keyNone m⟩
  · show (Lasting.Book.add bk l₀).keys = pl
    unfold Lasting.Book.add; dsimp only; rw [g.keys, epl]
    by_cases h : l₀ ∈ s.pairs <;> simp [h]
  · have ne : z ≠ kemCell l₀ := fun e => hz (e ▸ m0)
    rw [update_of_ne (by simpa using ne), update_of_ne (by simp)]
    exact g.same z fun h => hz (mlF z h)
  · by_cases e : l = l₀
    · subst e; simp only [update_self]; rfl
    · rw [update_of_ne (by simpa using fun h => e (kemCell_inj h)), update_of_ne (by simpa using e)]
      exact g.seed l (((mem l).1 hl).resolve_right e)
  · obtain ⟨l, e, h⟩ := g.coin d hd
    refine ⟨l, label_cons rfl e, ?_⟩
    rw [update_of_ne (by simpa using coin_ne_kem d l₀), update_of_ne (by simp)]; exact h
  · have h1 : l ∉ s.pairs := fun h => hl ((mem l).2 (.inl h))
    have h2 : l ≠ l₀ := fun h => hl ((mem l).2 (.inr h))
    rw [update_of_ne (by simpa using h2)]; exact g.seedNone l h1
  · rw [update_of_ne (by simp)] at hn'; exact g.coinMade l d hn'
  · obtain ⟨h1, h2, x, m, h3, h4, h5, h6⟩ := g.made e he
    refine ⟨h1, label_cons rfl h2, x, m, ?_, by rw [update_of_ne (by simp)]; exact h4, h5, h6⟩
    by_cases el : e.1 = l₀
    · rw [el] at h3 ⊢; rw [update_self, seedv x h3]
    · rw [update_of_ne (by simpa using el)]; exact h3
  · rw [update_of_ne (by simp)]; exact g.fresh z gid e hf fun h => hm (ml z h)
  · rcases (mem l).1 hl with h | h
    · exact g.pairs l h
    · subst h; exact ⟨hn, hq⟩
  · obtain ⟨h1, h2, h3, h4⟩ := g.gifts d hd
    obtain ⟨l, e⟩ := Option.ne_none_iff_exists'.1 h4
    exact ⟨h1, h2, h3, by rw [label_cons rfl e]; simp⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨(mem _).2 (.inr rfl), v, by simp, rfl⟩
    · obtain ⟨h1, x, h2, h3⟩ := g.shown y hy
      refine ⟨(mem _).2 (.inl h1), x, ?_, h3⟩
      by_cases el : (y.2.2.2, y.1, y.2.1) = l₀
      · rw [el] at h2 ⊢; rw [update_self, seedv x h2]
      · rw [update_of_ne (by simpa using el)]; exact h2
theorem key_serveF (l : Lab G) (t₁ : Still.State T) (b : Bk G × Unit) (K : Option G.W.kem.EK → Top T β)
    (h : l ∈ b.1.keys ∨ b.1.keys.length < M.keys) :
    (kem (.key l) >>= K).serve (downL false c) (t₁, b) = (call (Sum.inr (Sum.inl l)) : Prog (Z5 T) (V5 T) Dig) >>=
      fun v => (K (some (G.W.kem.gen v).1)).serve (downL false c) (t₁, (b.1.add l, ())) := by
  rw [Keygen.serve_bind']; unfold kem
  rw [serve_call, downL_key c false l t₁ b h, bind_map_left]
theorem couple_publishF (k : ℕ) (r : RecoveryData G) (q : Party G) {s : Over G} (t : Still.State T) (b : Bk G × Unit) (A : Tab (V3 T))
    (B : Tab (V5 T)) (hl : s.lost = false) (g : GoodF s b.1 A B) (ag : ∀ o, A (.inr o) = B (.inl (.inr o))) :
    CoupleF c (.publish k r q) ((s, t), A) (((s, t), b), B) := by
  refine couple_specialF c t b A B hl ?_
  show LC law3 law5 ((if _ then _ else _ : Mid T _).serve down t) A ((if _ then _ else _ : Top T _).serve (downL false c) (t, b)) B PostF
  split_ifs with hk
  · refine couple_checkedF c r none _ _ t b A B g ag fun gid pub t₁ A₁ B₁ hfar g₁ ag₁ => ?_
    cases hp : addPair (s.pairs) (k, gid, q) with
    | none => simp only [Option.elim]; exact .pure ⟨rfl, rfl, ag₁, fun _ => g₁⟩
    | some pl =>
      simp only [Option.elim]
      have hq : Honest q := hk.2
      obtain ⟨epl, room⟩ := addPair_some hp
      have hroom : (k, gid, q) ∈ b.1.keys ∨ b.1.keys.length < M.keys := by
        rw [g₁.keys]; by_cases h : (k, gid, q) ∈ s.pairs
        · exact .inl h
        · exact .inr (room h)
      have hn : gid ∈ ({ s with near := (gid, pub) :: s.near } : Over G).near.map (·.1) := by simp
      have hAB : A₁ (.inl (kemCell (k, gid, q))) = B₁ (.inr (.inl (k, gid, q))) := by
        by_cases h : (k, gid, q) ∈ s.pairs
        · exact g₁.seed _ h
        · have nm : ¬ Moved ({ s with near := (gid, pub) :: s.near } : Over G) (kemCell (k, gid, q)) := by
            rintro (⟨l, hl, e⟩ | ⟨d, _, e⟩)
            · exact h (kemCell_inj e ▸ hl)
            · exact coin_ne_kem d _ e.symm
          rw [g₁.same _ (fun h' => h'.elim nm fun ⟨o, _, e⟩ => by simp [kemCell] at e), g₁.fresh _ gid (shaped_kem hq) hfar nm,
            g₁.seedNone _ h]; rfl
      rw [pairOf_serve, key_serveF c _ _ _ _ hroom]
      refine LC.bind (I := fun v A₂ v' B₂ => v = v' ∧ A₂ = update A₁ (.inl (kemCell (k, gid, q))) (some v) ∧
          B₂ = update B₁ (.inr (.inl (k, gid, q))) (some v) ∧
          (B₁ (.inr (.inl (k, gid, q))) = none ∨ B₁ (.inr (.inl (k, gid, q))) = some v)) ?_
        fun v A₂ v' B₂ ⟨e1, e2, e3, e4⟩ => ?_
      · cases e : B₁ (.inr (.inl (k, gid, q))) with
        | some v => exact LC.set (hAB.trans e) e ⟨rfl, (update_eq_self_iff.2 (hAB.trans e).symm).symm,
            (update_eq_self_iff.2 e.symm).symm, .inr rfl⟩
        | none =>
          exact LC.fresh (z := (Sum.inl (kemCell (k, gid, q)) : Z3 T)) (z' := (Sum.inr (Sum.inl (k, gid, q)) : Z5 T)) (f := fun v : Dig => v)
            (hAB.trans e) e (by exact law_seed (k, gid, q)) fun v => ⟨rfl, by convert rfl, by convert rfl, .inl rfl⟩
      · subst e1 e2 e3
        refine .pure ⟨rfl, rfl, fun o => ?_, fun _ => g₁.pair hp hn hq v e4⟩
        rw [update_of_ne (by simp), update_of_ne (by simp)]; exact ag₁ o
  · exact .pure ⟨rfl, rfl, ag, fun _ => g⟩
end Rime.Estimates.Repair.Moves.Kem
