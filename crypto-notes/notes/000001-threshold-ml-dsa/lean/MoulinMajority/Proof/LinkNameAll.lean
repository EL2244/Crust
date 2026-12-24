import Moulin.Proof.Layer.Prim.PairTop
import MoulinMajority.Proof.LinkNameRel
open Common.Hop
noncomputable section
namespace MoulinMajority.Linking.Name
open Classical Function Shared.Games Moulin.Proof Common Shared.Gauss.Tool
open Shared.Gauss hiding Dig
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {s : Safe G} {ρ : KemState G} {t : HiddenStore G}

def Post (k : Kit G) (t₀ : HiddenStore G) (g : Log) (x : SecretCall G) (b : x.Reply × Safe G × KemState G) (T : TL) (b' : x.Reply × HiddenStore G) (T' : TR) : Prop :=
  b.1 = b'.1 ∧ Sym b.2.1 b.2.2 b'.2 ∧ Tabs b.2.1 b.2.2 b'.2 T T' ∨ ¬ Apart0 b.2.2 ∨ (g.note k t₀ x b'.1).bad = true
theorem snoc {α γ : Type} {Rl : α → γ → Prop} {l l'} (h : List.Forall₂ Rl l l') {a c} (d : Rl a c) : List.Forall₂ Rl (l ++ [a]) (l' ++ [c]) :=
  List.rel_append h (.cons d .nil)
theorem KemVal.grow {b e} (u : KemVal ρ b e) (z) : KemVal (ρ.1, ρ.2 ++ [z]) b e := by
  cases e with
  | inl a => obtain ⟨y, h, e⟩ := u; exact ⟨y, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h).1]; exact h, e⟩
  | inr _ => exact u
variable (h : Sym s ρ t) (g : Log) {T : TL} {T' : TR} (u : Tabs s ρ t T T')
include h u
theorem step_seed {F F'} (x : Extra νR F') (w : ∀ b T b' T', Post k t g .seed b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k .seed (s, ρ)) T) F ≤ avg (lazyT νR (level k 1 t .seed) T') F' := by
  have e := u.nameNone _ le_rfl
  rw [left_seed, right_seed, avg_lazy_pure, ← x.2 _ (bytesOf (.name t.names.length)), avg_lazy_draw, bytesOf, avg_lazy_none _ e]
  refine avg_le_avg fun v _ => ?_
  rw [avg_lazy_pure, lazyT_ret, avg_pure]; dsimp only
  have xt := put_ext e v
  refine w _ _ _ _ (.inl ⟨u.names.length_eq, ⟨h.1, h.2, h.3, h.4, h.5, h.6, fun y m => ⟨(h.made y m).1, ?_, (h.made y m).2.2⟩⟩,
    fun f => by rw [put_ne _ _ (by simp), u.pub], fun a y e => (u.kem a y e).mono xt,
    fun a l => by rw [put_ne _ _ (by simp), u.kemNone a l], fun c l => ?_, u.pairs.imp fun _ _ => .mono xt,
    snoc (u.names.imp fun b e r => ?_) ⟨by simp, ?_⟩⟩)
  · have := (h.made y m).2.1; simp; omega
  · simp only [List.length_append, List.length_singleton] at l
    rw [put_ne _ _ (by simp; omega), u.nameNone c (by omega)]
  · cases e; exacts [⟨by have := r.1; simp; omega, r.2.mono xt⟩, r]
  · have : t.made.find? (·.2 = t.names.length) = none := List.find?_eq_none.2 fun y m => by simpa using (h.made y m).2.1.ne
    unfold nameOf; simp only [this]; exact Known.ask (put_self ..) _
theorem step_enc (i) {F F'} (x : Extra νR F') (w : ∀ b T b' T', Post k t g (.enc (.inl i)) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.enc (.inl i)) (s, ρ)) T) F ≤ avg (lazyT νR (level k 1 t (.enc (.inl i))) T') F' := by
  have l : t.cts.length = ρ.2.length := by rw [h.cts, List.length_map]
  have e := u.kemNone _ le_rfl
  rw [left_enc_host, right_enc_host, avg_lazy_draw, avg_const, l]
  split_ifs with c
  swap
  · rw [avg_lazy_pure, avg_lazy_pure]; exact w _ _ _ _ (.inl ⟨rfl, h, u⟩)
  rw [avg_lazy_draw, Hyb.avg_prod, avg_lazy_map, sample, avg_lazy_draw]
  refine avg_le_avg fun m _ => ?_
  rw [lazyT_ret, avg_pure, ← x.2 _ (bytesOf (.kem ρ.2.length)), bytesOf, avg_lazy_none _ e]
  refine avg_le_avg fun v _ => ?_
  rw [avg_lazy_pure, lazyT_ret, avg_pure]; dsimp only
  have xt := put_ext e v
  by_cases n : Apart0 (ρ.1, ρ.2 ++ [(i, (k.K.enc (k.K.gen (ρ.1 i)).1 m).1, List.ofFn v)])
  swap
  · exact w _ _ _ _ (.inr (.inl n))
  have ec : t.cts ++ [(i, (k.K.enc (k.K.gen (t.seeds i)).1 m).1)] =
      (ρ.2 ++ [(i, (k.K.enc (k.K.gen (ρ.1 i)).1 m).1, List.ofFn v)]).map fun y => (y.1, y.2.1) := by simp [h.cts, h.seeds]
  refine w _ _ _ _ (.inl ⟨by simp [h.seeds, h.kems.length_eq], ⟨h.1, ec, ec.symm ▸ n, h.4, snoc (h.kems.imp fun _ _ r => r.grow _) ⟨_, List.getElem?_concat_length, rfl⟩, h.6, h.7⟩,
    fun f => by rw [put_ne _ _ (by simp), u.pub], fun a y ha => ?_, fun a l => ?_,
    fun a l => by rw [put_ne _ _ (by simp), u.nameNone a l], u.pairs.imp fun _ _ => .mono xt, u.names.imp fun _ _ => .mono xt⟩)
  · rcases lt_or_ge a ρ.2.length with l | l
    · exact (u.kem a y (by rwa [List.getElem?_append_left l] at ha)).mono xt
    · obtain rfl : a = ρ.2.length := by have := (List.getElem?_eq_some_iff.1 ha).1; simp at this; omega
      obtain rfl : _ = y := by simpa using ha
      exact Known.ask (put_self ..) _
  · simp only [List.length_append, List.length_singleton] at l
    rw [put_ne _ _ (by simp; omega), u.kemNone a (by omega)]
theorem step_pair (i ct n x y) {F F'} (xt : Extra νR F') (w : ∀ b T b' T', Post k t g (.pair i ct n x y) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.pair i ct n x y) (s, ρ)) T) F ≤ avg (lazyT νR (level k 1 t (.pair i ct n x y)) T') F' := by
  have r := getD_rel (a := []) (c := .inr []) h.kems rfl n
  have d := dec_val (k := k) h i ct
  rw [left_pair]
  cases e : t.kems.getD n (.inr []) with
  | inr a =>
    rw [right_pair_raw k 1 e]; rw [e] at r
    refine ((kemT r _).bind fun a => (kemT d _).maps fun v T T' u => .inl ⟨u.pairs.length_eq, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩,
      u.1, u.2, u.3, u.4, snoc u.pairs rfl, u.6⟩) T T' F F' u w
  | inl a =>
    rw [right_pair k 1 e]; rw [e] at r
    refine touch ((kemT r _).two (kemT d _) (noDraw_kemAt ..) (noDraw_kemAt ..) _) u xt _ ?_
    rintro _ T _ T' ⟨v, v', rfl, u, kn, kn'⟩
    unfold joined; split_ifs with m
    · obtain ⟨c, eb, m⟩ := m
      refine w _ _ _ _ (.inl ⟨u.pairs.length_eq, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, u.1, u.2, u.3, u.4, snoc u.pairs ?_, u.6⟩)
      rw [eb] at kn' ⊢
      refine ⟨List.mem_map.2 ⟨_, m, rfl⟩, ?_⟩
      obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨_, m, by simp⟩ : (t.edges.find? (·.1.1 = c)).isSome)
      obtain rfl : z = _ := List.inj_on_of_nodup_map h.edges (List.mem_of_find?_eq_some hz) m (by simpa using List.find?_some hz)
      unfold pairKey; simp only [hz]; rw [xor64_comm]
      exact kn'.bind (kn.bind (Known.pure _ _))
    by_cases c : a ∈ t.edges.map (·.1.1)
    · refine w _ _ _ _ (.inr (.inr ?_))
      unfold Log.note; simp only [e]; unfold Mutual at m; rw [if_neg m]; simp only [h.apart, c, true_or, decide_true, Bool.and_self, Bool.or_true]
    refine w _ _ _ _ (.inl ⟨u.pairs.length_eq, ⟨h.1, h.2, h.3, h.4, h.5, ?_, fun z m => ⟨by simp [(h.made z m).1], (h.made z m).2⟩⟩,
      u.1, u.2, u.3, u.4, snoc (u.pairs.imp fun b e r => ?_) ⟨by simp, ?_⟩, u.names.imp fun b e r => ?_⟩)
    · rw [List.map_append]; exact h.edges.concat c |>.perm (by simp)
    · cases e; exacts [⟨by simp [r.1], (pairKey_edge 1 r.1 ..).symm ▸ r.2⟩, r]
    · have : t.edges.find? (·.1.1 = a) = none := List.find?_eq_none.2 fun z m e => c (List.mem_map.2 ⟨z, m, by simpa using e⟩)
      unfold pairKey; simp only [List.find?_append, this, List.find?_cons, decide_true, Option.none_or]
      exact kn.bind (kn'.bind (Known.pure _ _))
    · cases e; exacts [⟨r.1, (nameOf_edge 1 (fun z m => (h.made z m).1) ..).symm ▸ r.2⟩, r]
theorem step_run (n y) {F F'} (xt : Extra νR F') (w : ∀ b T b' T', Post k t g (.run n y) b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k (.run n y) (s, ρ)) T) F ≤ avg (lazyT νR (level k 1 t (.run n y)) T') F' := by
  have p := pairT (s := s) (ρ := ρ) (t := t) n "run" (encode y)
  have r := getD_rel (a := []) (c := .inr []) u.pairs rfl n
  have grow (T') (t' : HiddenStore G) (l : t'.names.length = t.names.length + 1) (e : ∀ c < t.names.length, nameOf 1 t' c = nameOf 1 t c) (b e')
      (r : NameVal t T' b e') : NameVal t' T' b e' := by cases e'; exacts [⟨by have := r.1; omega, (e _ r.1).symm ▸ r.2⟩, r]
  rw [left_run]
  cases e : t.pairs.getD n (.inr []) with
  | inr a =>
    rw [right_run_raw k 1 e]; rw [e] at p
    refine (p.maps fun v T T' u => .inl ⟨u.names.length_eq, ⟨h.1, h.2, h.3, h.4, h.5, h.6, fun z m => ⟨(h.made z m).1, ?_, (h.made z m).2.2⟩⟩,
      u.1, u.2, u.3, fun c l => u.4 c (by simp at l; omega), u.5, snoc (u.names.imp (grow T' { t with names := t.names ++ [.inr (v.read 0 64)] } (by simp) fun _ _ => rfl)) rfl⟩) T T' F F' u w
    have := (h.made z m).2.1; simp; omega
  | inl c =>
    rw [right_run k 1 e, avg_lazy_map]; rw [e] at p r
    refine touch (p.known (noDraw_pairAt ..)) u xt _ ?_
    rintro v T _ T' ⟨rfl, u, kn⟩
    have cc := classOf_cases (t := t) c y
    have lt : classOf t c y < t.names.length + 1 := cc.elim (fun m => (h.made _ m).2.1.trans (Nat.lt_succ_self _)) fun m => by omega
    refine w _ _ _ _ (.inl ⟨u.names.length_eq, ⟨h.1, h.2, h.3, h.4, h.5, h.6, fun z m => ?_⟩, u.1, u.2, u.3,
      fun c l => u.4 c (by simp [ran] at l; omega), u.5,
      snoc (u.names.imp (grow T' _ (by simp [ran]) fun _ l => nameOf_ran 1 y l)) ⟨by simpa [ran] using lt, ?_⟩⟩)
    · have one (z) (m : z ∈ t.made) (e : z.2 = classOf t c y) : z.1 = (c, encode y) :=
        cc.elim (fun m' => (h.made z m).2.2 _ m' e) fun m' => by have := (h.made z m).2.1; omega
      simp only [ran, List.mem_append, List.mem_singleton, List.length_append, List.length_singleton] at m ⊢
      rcases m with m | rfl
      · refine ⟨(h.made z m).1, (h.made z m).2.1.trans (Nat.lt_succ_self _), ?_⟩
        rintro z' (m' | rfl); exacts [(h.made z m).2.2 z' m', one z m]
      · refine ⟨r.1, lt, ?_⟩
        rintro z' (m' | rfl); exacts [fun e => (one z' m' e.symm).symm, fun _ => rfl]
    · rw [nameOf_new 1 y fun z m => (h.made z m).2]; exact kn.map _
theorem step_wide {F F'} (w : ∀ b T b' T', Post k t g .wideMask b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k .wideMask (s, ρ)) T) F ≤ avg (lazyT νR (level k 1 t .wideMask) T') F' := by
  have e (key : Bytes) : Twins νL νR (Tabs s ρ t) (each 4 fun j => g0 "draw" [key, text "wide", le 2 j])
      (each 4 fun j => pub (.g (label "draw") (encode [key, text "wide", le 2 j]))) := Twins.each fun j => pubT (.g _ _)
  have p (v : Vals) (T T') (u : Tabs s ρ t T T') : Post k t g .wideMask (v, s, ρ) T (v, t) T' := .inl ⟨rfl, h, u⟩
  rw [left_wide, right_wide k t (by decide)]
  exact Twins.bind (Ψ := Post k t g .wideMask) (show Twins νL νR (Tabs s ρ t) (fresh 64) (fresh 64) from (Twins.sample _).map List.ofFn)
    (fun key => (e key).maps fun v => p (wideOf v)) T T' F F' u w
omit h u in
theorem serve_prf {β : Type} (f : Stream → β) (key : Bytes) (w : String) (z : List Bytes) : (fun r => (r.1.1, r.1.2, r.2)) <$>
    ((f ·, s) <$> Safe.prfAt key w z).serve (Hop.under Fun.Ans (ring0 k)) ρ = (f ·, s, ρ) <$> prf0 key w (encode z) := rfl
omit h u in
theorem left_marks (n x) : left k (.refused n (.inl x)) (s, ρ) = x.input.elim (pure ([], s, ρ)) fun y =>
    (·.refused (modulus x.2.1), s, ρ) <$> g0 y.1 (s.names.getD n [] :: y.2) := by
  unfold left Law.nest; dsimp only; unfold Safe.answer; dsimp only
  cases x.input
  exacts [rfl, serve_read k s ρ (·.refused (modulus x.2.1)) _]
theorem step (x : SecretCall G) {F F'} (xt : Extra νR F') (w : ∀ b T b' T', Post k t g x b T b' T' → F (b, T) ≤ F' (b', T')) :
    avg (lazyT νL (left k x (s, ρ)) T) F ≤ avg (lazyT νR (level k 1 t x) T') F' := by
  have same {β : Type} {p : P β} {p' : Lv β} (a : Twins νL νR (Tabs s ρ t) p p') (f : β → x.Reply) :
      avg (lazyT νL ((f ·, s, ρ) <$> p) T) F ≤ avg (lazyT νR ((f ·, t) <$> p') T') F' :=
    (a.maps fun _ _ _ u => .inl ⟨rfl, h, u⟩) T T' F F' u w
  cases x with
  | ask f => rw [right_ask k 1 h.shown]; exact same (pubT f) id
  | hash y => exact same (pubT (.hash y)) List.ofFn
  | hedge y n =>
    rw [left_hedge, right_hedge, avg_lazy_pure, avg_lazy_pure]
    exact w _ _ _ _ (.inl ⟨rfl, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, u.1, u.2, u.3, u.4, u.5, u.6⟩)
  | source => exact same (Twins.pure ()) id
  | nonce => exact same ((Twins.sample _).map List.ofFn) id
  | seed => exact step_seed h g u xt w
  | enc i =>
    cases i with
    | inl i => exact step_enc h g u i xt w
    | inr key =>
      rw [left_enc_key, right_enc_key]
      exact ((Twins.sample _).maps fun m T T' u => .inl ⟨by simp [h.kems.length_eq], ⟨h.1, h.2, h.3, h.4, snoc h.kems rfl, h.6, h.7⟩,
        u.1, u.2, u.3, u.4, u.5, u.6⟩) T T' F F' u w
  | pair i ct n x y => exact step_pair h g u i ct n x y xt w
  | outside i ct y => rw [left_outside]; exact same (kemT (dec_val h i ct) _) (·.read 0 64)
  | run n y => exact step_run h g u n y xt w
  | tag n y =>
    rw [left_tag]
    exact ((pairT n _ _).maps fun m T T' u => .inl ⟨rfl, ⟨h.1, h.2, h.3, h.4, h.5, h.6, h.7⟩, u.1, u.2, u.3, u.4, u.5, u.6⟩) T T' F F' u w
  | check n y τ => rw [left_check]; exact same (pairT n _ _) fun u => decide (τ = u.read 0 32)
  | commitHash n key y => rw [left_brief]; exact same (gT n _ _) (·.read 0 192)
  | onlinePad n y c => rw [left_late]; exact same (pairT n _ _) (drawsOf c)
  | draws n z =>
    rw [left_draws]; unfold level; dsimp only
    cases z.input
    exacts [same (Twins.pure 0) id, same (gT n _ _) (drawsOf z.2.1)]
  | dither n y r => rw [left_dith]; exact same (Twins.each fun j => gT n _ _) fun v => ditherOf r (nth v)
  | wideMask =>
    exact step_wide h g u w
  | disclose n l =>
    rw [left_show]
    have a : Couples νL νR (Tabs s ρ t) (Post k t g (.disclose n l)) (pure (s.names.getD n [], s, ρ)) (pure (s.names.getD n [], t)) :=
      (Twins.pure ()).maps (f := fun _ => _) (f' := fun _ => _) fun _ _ _ u => .inl ⟨rfl, h, u⟩
    exact Couples.known_right (f := fun b => pure (b, t)) _ (nameK n) a T T' F F' u w
  | refused n z =>
    rcases z with z | ⟨y, c⟩
    · rw [left_marks]; unfold level; dsimp only
      cases z.input
      exacts [same (Twins.pure []) id, same (gT n _ _) (·.refused (modulus z.2.1))]
    · rw [show left k (.refused n (.inr (y, c))) (s, ρ) = _ from serve_prf (·.refused (modulus c)) ..]
      exact same (pairT n _ _) (·.refused (modulus c))
end MoulinMajority.Linking.Name
namespace MoulinMajority.Linking
open Classical Function Shared.Games Common Shared.Gauss.Tool MoulinMajority.Linking.Name
theorem named : Named := fun G k C => by
  rw [chance_left]
  refine on_le_extra (fun σ T τ T' => Name.Sym σ.1 σ.2 τ.1 ∧ Tabs σ.1 σ.2 τ.1 T T') (fun σ => ¬ Apart0 σ.2) (fun τ => τ.2.bad = true)
    (left_lost k) (fun a σ u => by simp [u]) (won k 1) (fun a τ u => by simp [Log.verdict, u]) (fun F F' w => ?_)
    (fun x σ T τ T' F F' u _ xt w => ?_) (fun a σ T τ T' u l => ?_) C
  · unfold first0 begin HiddenStore.first
    rw [avg_lazy_map, avg_lazy_map, avg_lazy_map, sample, sample, avg_lazy_draw, avg_lazy_draw]
    refine avg_le_avg fun x _ => ?_
    rw [lazyT_ret, lazyT_ret, avg_pure, avg_pure]
    exact w _ _ _ _ _ ⟨⟨rfl, rfl, .nil, rfl, .nil, .nil, by simp⟩, fun _ => rfl, by simp, fun _ _ => rfl, fun _ _ => rfl, .nil, .nil⟩
  · unfold noted; rw [avg_lazy_map]
    refine step u.1 τ.2 u.2 x ⟨fun _ => xt.1 _, fun _ q b T => xt.2 _ q (b.1, b.2, τ.2.note k τ.1 x b.1) T⟩ fun b T b' T' p => w _ _ _ _ _ _ ?_
    exact p.imp (fun p => ⟨p.1, p.2⟩) id
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at l
    simp [Log.verdict, l.1, u.1.apart]
end MoulinMajority.Linking
