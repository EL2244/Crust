-- Counterpart under static corruption: `MoulinHelped.Proof.Fast.LinkPlacePad`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceEasy
import MoulinHelped.Adaptive.OnBytes.Proof.FastLinkPlaceSends
open Moulin MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Fast.Link
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Adaptive.OnBytes.Linking MoulinHelped.Adaptive.OnBytes.Linking.Place
open Moulin.Engine (nth)
open Common.Hop (avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (X)
open scoped ENNReal
variable {G : Setup} {k : Kit G} {g : Fixed} {x : Vault G} {s s₀ : HiddenStore G} {l : Link G} {j : Party G} {h : Bool}
  {S : Place → Place → Prop} {Fl : Finset (Party G)} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop}

/-- The program acts on the right store alone. -/
def Aside (k : Kit G) (g : Fixed) (x : Vault G) {β : Type} (q : Low G β) : Prop :=
  ∀ s', ∃ ν : PMF (β × HiddenStore G), ∀ z T H, rr k g x q (z, s', T) H = avg ν fun y => H (y.1, z, y.2, T)
theorem Aside.pure {β : Type} (v : β) : Aside k g x (Pure.pure v) := fun s' => ⟨.pure (v, s'), fun _ _ _ => by rw [rr_pure, avg_pure]⟩
theorem Aside.safely (y : SecretCall G) : Aside k g x (OnBytes.safely y) := fun s' => ⟨fixed (gc g) (s'.answer k y), fun z T _ => rr_safely k g x y (z, s', T) _⟩
theorem Aside.bind {β γ : Type} {q : Low G β} {f : β → Low G γ} (h : Aside k g x q) (h' : ∀ v, Aside k g x (f v)) : Aside k g x (q >>= f) := fun s' => by
  obtain ⟨ν, e⟩ := h s'
  choose ν' e' using h'
  exact ⟨ν.bind fun y => ν' y.1 y.2, fun z T H => by simp only [rr_bind, e, e', avg_bind']⟩
theorem Aside.mapM {β ι : Type} {f : ι → Low G β} (h : ∀ i, Aside k g x (f i)) (L : List ι) : Aside k g x (L.mapM f) := by
  induction L with
  | nil => exact .pure _
  | cons i L ih => rw [List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => .pure _
theorem rekeyed {K' : List (SessionId G)} {t : Tri G} (c : Core S Fl K O U D t) (h : ∀ J, J ∈ K ↔ J ∈ K') : Core S Fl K' O U D t :=
  ⟨c.same, c.look, c.held, fun T m J => (c.keys T m J).trans (h J), c.free, c.used, c.good, c.lab, c.shift⟩
theorem sim_alike {y : SecretCall G} (n : ¬ y matches .disclose .. | .fall ..) {t : Tri G} {Q : y.Reply → y.Reply → Tri G → Prop} (q : Sh y.Reply)
    (e : t.1.answer k y = (·, t.1) <$> q) (e' : t.2.1.answer k y = (·, t.2.1) <$> q) (h : ∀ v, Q v v t) :
    Sim k g x (safely y) (safely y) (· = t) Q := .atom fun t' w F F' hF => by
  subst w
  simp only [plain_eq _ n, e, e', fixed_map, avg_map]
  rw [avg_comm]; exact avg_mono _ fun v => hF v v t' (h v)
/-- What a pad under an open key reads. It leaves the store as it is. -/
def readOpen (s : HiddenStore G) (e : ℕ ⊕ Bytes) (y : List Bytes) (h : Bool) : Sh Drawn := let y := y ++ [le 8 (modulus h)]
  e.elim (fun c => let p : Place := (1, c, label "pad", encode y)
    match s.fixed.lookup p with | some (.draws _ v, _) => pure v | _ => (fun u i => u.draw (modulus h) i) <$> s.own p)
    fun b => (fun u i => u.draw (modulus h) i) <$> s.ask (.prf b (label "pad") (encode y))
theorem pad_open {n e y} (po : s.pairs[n]? = some e) (op : ∀ c, e = .inl c → c ∈ s.shownPairs.map (·.1)) :
    s.answer k (.onlinePad n y h) = (·, s) <$> readOpen s e y h := by
  rcases e with c | b
  · have sh : s.Shown (1, c, label "pad", encode (y ++ [le 8 (modulus h)])) := .inr ⟨rfl, op c rfl⟩
    simp only [HiddenStore.answer, getD_of po, Sum.elim_inl, readOpen, HiddenStore.draws]
    generalize s.fixed.lookup _ = o
    rcases o with _ | ⟨_ | _ | _ | _, _⟩ <;> simp only [if_pos sh, HiddenStore.drawn, Functor.map_map, map_pure]
  · simp only [HiddenStore.answer, getD_of po, Sum.elim_inr, readOpen, HiddenStore.drawn, HiddenStore.prfAt, Functor.map_map]
theorem read_open {t : Tri G} (c : Core S Fl K O U D t) {e y} (op : ∀ c, e = .inl c → c ∈ t.1.shownPairs.map (·.1)) :
    readOpen t.2.1 e y h = readOpen t.1 e y h := by
  rcases e with c' | b
  · have sh : Place.Shown t.1 (1, c', label "pad", encode (y ++ [le 8 (modulus h)])) := .inr ⟨rfl, op c' rfl⟩
    simp only [readOpen, Sum.elim_inl, (c.look _ (c.free_of (.inl sh))).resolve_right fun u => u.2.1 sh, c.own (.inl sh) (c.free_of (.inl sh))]
  · simp only [readOpen, Sum.elim_inr, c.ask]
theorem sim_open {n e y} {t : Tri G} (c : Core S Fl K O U D t) (po : t.1.pairs[n]? = some e) (op : ∀ c, e = .inl c → c ∈ t.1.shownPairs.map (·.1)) :
    Sim k g x (safely (.onlinePad n y h)) (safely (.onlinePad n y h)) (· = t) fun v v' t' => v = v' ∧ t' = t :=
  sim_alike (by simp) (readOpen t.1 e y h) (pad_open po op)
    ((pad_open (by rw [c.same]; exact po) (by rw [c.same]; exact op)).trans (by rw [read_open c op])) fun _ => ⟨rfl, rfl⟩
def piece (l : Link G) (j : Party G) (x y : Drawn) : Vals :=
  fun n => (if l.party < j then 1 else -1 : Twin) * (((nth x n : ℕ) : Fp), ((nth y n : ℕ) : Fq))
def late1 (l : Link G) (j : Party G) (h : Bool) : Low G Drawn :=
  safely (.onlinePad (l.keys j) [l.digest, l.task.part (min l.party j), l.task.part (max l.party j)] h)
def padOne (l : Link G) (j : Party G) : Low G Vals := late1 l j false >>= fun x => late1 l j true >>= fun y => pure (piece l j x y)
theorem pads_eq (ideal : Bool) : l.pads ideal = List.sum <$> (((l.task.signers.erase l.party).sort (· ≤ ·)).filter fun j =>
    l.party ∈ l.task.signers ∧ (¬ ideal ∨ j ∈ l.fallen)).mapM (padOne l) := by
  unfold Link.pads; congr 2; funext j
  have : (if l.party < j then [l.party, j] else [j, l.party]).map l.task.part = [l.task.part (min l.party j), l.task.part (max l.party j)] := by
    split_ifs with c
    exacts [by rw [min_eq_left c.le, max_eq_right c.le]; rfl, by rw [min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c)]; rfl]
  simp only [padOne, late1, seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  erw [this]; rfl
structure PScene (s : HiddenStore G) (K : List (SessionId G)) (O : Place → Ent G → Prop) (U : Place → Prop) (l : Link G) : Prop where
  key : padKey l ∈ K
  own : ∀ j ∈ mates l.fallen l, ∀ h, O (ppt s l j h) (pent l j h) ∧ (∀ q, O q (pent l j h) → q = ppt s l j h) ∧
    (∀ e, O (ppt s l j h) e → e = pent l j h) ∧ U (ppt s l j h)
  hid : ∀ j ∈ mates l.fallen l, ∃ c, pairOf s l j = some (.inl c) ∧ c ∉ s.shownPairs.map (·.1)
  seen : ∀ j ∈ l.task.signers ∩ l.fallen, Open s l j
def PMid (S : Place → Place → Prop) (Fl : Finset (Party G)) (K : List (SessionId G)) (O : Place → Ent G → Prop) (U D : Place → Prop) (s₀ : HiddenStore G) (t : Tri G) : Prop := Core S Fl K O U D t ∧ Grow s₀ t.1
theorem sim_hid (sc : PScene s K O U l) (m : j ∈ mates l.fallen l) (live : Fl = l.fallen ∧ l.party ∉ l.fallen) (gr : Grow s s₀) : Sim k g x (late1 l j h) (pure (0 : Drawn)) (PMid S Fl K O U D s₀)
    fun v _ t => PMid S Fl K O U D s₀ t ∧ Has t.1 (ppt s l j h) h v := Sim.of fun t ⟨c, gt⟩ => by
  have ps : t.1.pairs = s.pairs := by rw [(gr.trans gt).1]
  obtain ⟨c', po, nsh⟩ := sc.hid j m
  have sp : t.1.shownPairs = s.shownPairs := by rw [(gr.trans gt).1]
  obtain ⟨o1, o2, o3, o4⟩ := sc.own j m h
  have lv : (pent l j h).2.1 ∉ Fl ∧ (pent l j h).2.2.1 ∉ Fl := by
    have jf := (mem_sdiff.1 (mem_of_mem_erase m)).2
    rw [live.1]; simp only [pent]
    constructor
    · rcases min_choice l.party j with e | e <;> rw [e]; exacts [live.2, jf]
    · rcases max_choice l.party j with e | e <;> rw [e]; exacts [live.2, jf]
  refine Sim.unsample (.lone fun t' q F F' hF => ?_)
  subst q
  have := draws_left (g := g) (e := pent l j h) c o1 sc.key lv o2 o3 o4 nofun (fun _ w => w.elim (fun w => absurd w.1 (by show (1 : Fin 4) ≠ 2; decide)) fun w => nsh (by simpa [ppt, po, sp] using w.2)) F
    (fun s' => F' (0, s')) fun v t₁ c₁ g₁ has => hF v 0 t₁ ⟨⟨c₁, gt.trans g₁⟩, has⟩
  simp only [ppt, po, Option.bind_some, Sum.getLeft?_inl, Option.getD_some] at this
  simp only [Linking.plain, HiddenStore.answer, ps, getD_of po, Sum.elim_inl, avg_pure]
  exact this
theorem sim_seen (sc : PScene s K O U l) (m : j ∈ l.task.signers ∩ l.fallen) (gr : Grow s s₀) : Sim k g x (late1 l j h) (late1 l j h) (PMid S Fl K O U D s₀)
    fun v v' t => v = v' ∧ PMid S Fl K O U D s₀ t := Sim.of fun t ⟨c, gt⟩ => by
  obtain ⟨e, po, op⟩ := sc.seen j m
  exact (sim_open c (by rw [(gr.trans gt).1]; exact po) (by rw [(gr.trans gt).1]; exact op)).mono (fun _ q => q) fun _ _ _ q => ⟨q.1, q.2 ▸ ⟨c, gt⟩⟩
def Agree (s : HiddenStore G) (l : Link G) (s₁ : HiddenStore G) (T : Tabs G) : Prop :=
  ∀ j ∈ mates l.fallen l, ∀ h v, Has s₁ (ppt s l j h) h v → valE T (pent l j h) = v
def signed (l : Link G) (T : Tabs G) (j : Party G) : Vals := piece l j (valE T (pent l j false)) (valE T (pent l j true))
theorem sim_pads (sc : PScene s K O U l) (live : Fl = l.fallen ∧ l.party ∉ l.fallen) (M : List (Party G)) : (∀ j ∈ M, j ∈ l.task.signers.erase l.party) → ∀ {s₀}, Grow s s₀ →
    Sim k g x (M.mapM (padOne l)) ((M.filter (· ∈ l.fallen)).mapM (padOne l)) (PMid S Fl K O U D s₀) fun r r' t => PMid S Fl K O U D s₀ t ∧
      (∀ T, Agree s l t.1 T → r.sum = ((M.filter (· ∉ l.fallen)).map (signed l T)).sum + r'.sum) ∧
      ∀ j ∈ M, j ∉ l.fallen → ∀ h, (t.1.fixed.lookup (ppt s l j h)).isSome := by
  induction M with
  | nil => exact fun _ _ _ => Sim.pure fun t c => ⟨c, fun _ _ => by simp, nofun⟩
  | cons j M ih =>
    intro sub s₀ gr
    have mj := mem_erase.1 (sub j (by simp))
    have ih' {s₁} (g₁ : Grow s s₁) := ih (fun i h => sub i (by simp [h])) g₁
    rw [List.mapM_cons]
    by_cases c : j ∈ l.fallen
    · rw [List.filter_cons_of_pos (by simpa using c), List.filter_cons_of_neg (by simpa using c), List.mapM_cons]
      have m := mem_inter.2 ⟨mj.2, c⟩
      refine Sim.bind (Q := fun v v' t => v = v' ∧ PMid S Fl K O U D s₀ t) ((sim_seen sc m gr).bind fun v v' => Sim.of fun t ⟨e, p⟩ =>
        ((sim_seen sc m gr).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind fun w w' => Sim.pure fun t₂ ⟨e', p'⟩ => ⟨by rw [e, e'], p'⟩)
        fun v v' => Sim.of fun t ⟨e, p⟩ => ((ih' gr).mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind fun r r' => Sim.pure fun t₂ ⟨p', u, u'⟩ =>
          ⟨p', fun T a => ?_, List.forall_mem_cons.2 ⟨fun n => (n c).elim, u'⟩⟩
      rw [List.sum_cons, List.sum_cons, u T a, e]; abel
    · rw [List.filter_cons_of_neg (by simpa using c), List.filter_cons_of_pos (by simpa using c)]
      have m : j ∈ mates l.fallen l := mem_erase.2 ⟨mj.1, mem_sdiff.2 ⟨mj.2, c⟩⟩
      have two : Sim k g x (padOne l j) (pure ()) (PMid S Fl K O U D s₀) fun y _ t => PMid S Fl K O U D s₀ t ∧
          ∃ v w, y = piece l j v w ∧ Has t.1 (ppt s l j false) false v ∧ Has t.1 (ppt s l j true) true w := by
        have := (sim_hid (k := k) (g := g) (x := x) (S := S) (D := D) (h := false) sc m live gr).bind (f := fun v => late1 l j true >>= fun y => pure (piece l j v y))
          (f' := fun _ => pure (0 : Drawn) >>= fun _ => pure ()) (Q' := fun y _ t => PMid S Fl K O U D s₀ t ∧
            ∃ v w, y = piece l j v w ∧ Has t.1 (ppt s l j false) false v ∧ Has t.1 (ppt s l j true) true w)
          fun v _ => Sim.of fun t₁ ⟨⟨c₁, g₁⟩, a⟩ => ((sim_hid sc m live (gr.trans g₁)).mono (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩)
            fun _ _ _ h => h).bind fun w _ => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, b⟩ => ⟨⟨c₂, g₁.trans g₂⟩, v, w, rfl, a.grow g₂, b⟩
        simp only [LawfulMonad.pure_bind] at this; exact this
      refine two.left fun y => Sim.of fun t₁ ⟨⟨c₁, g₁⟩, v, w, e, a, b⟩ => ?_
      rw [← bind_pure ((M.filter _).mapM _)]
      refine ((ih' (gr.trans g₁)).mono (fun t' (q : t' = t₁) => by subst q; exact ⟨c₁, .refl _⟩) fun _ _ _ h => h).bind
        fun r r' => Sim.pure fun t₂ ⟨⟨c₂, g₂⟩, u, u'⟩ => ⟨⟨c₂, g₁.trans g₂⟩, fun T ag => ?_, List.forall_mem_cons.2 ⟨fun _ h => by
          cases h; exacts [by rw [(a.grow g₂).1]; rfl, by rw [(b.grow g₂).1]; rfl], u'⟩⟩
      rw [List.sum_cons, List.map_cons, List.sum_cons, u T ag, signed, ag j m _ _ (a.grow g₂), ag j m _ _ (b.grow g₂), e, add_assoc]
theorem signed_eq (T : Tabs G) : signed l T j = if l.party < j then nth (tab T (padKey l) l.party j .online) else -nth (tab T (padKey l) j l.party .online) := by
  funext n
  have one (a : Fin (2 ^ 21) → Twin) : ((((nth (halfOf false a) n : ℕ) : Fp), ((nth (halfOf true a) n : ℕ) : Fq)) : Twin) = nth a n := by
    unfold nth; split_ifs <;> simp [halfOf]
  unfold signed piece valE valT pent
  split_ifs with c
  · simp only [min_eq_left c.le, max_eq_right c.le, one, one_mul]
  · simp only [min_eq_right (not_lt.1 c), max_eq_left (not_lt.1 c), one, neg_one_mul, Pi.neg_apply]
theorem sum_signed (kp : l.party ∈ l.task.signers \ l.fallen) (T : Tabs G) :
    ((((l.task.signers.erase l.party).sort (· ≤ ·)).filter (· ∉ l.fallen)).map (signed l T)).sum =
      padOver l.party (l.task.signers \ l.fallen) (fun i => (tab T (padKey l) l.party i, tab T (padKey l) i l.party)) .online := by
  rw [← List.sum_toFinset _ ((sort_nodup ..).filter _), padOver, if_pos kp]
  refine sum_congr (by ext j; simp; tauto) fun j _ => signed_eq T
theorem aside_pads (M : List (Party G)) : Aside k g x (M.mapM (padOne l)) :=
  .mapM (fun _ => Aside.bind (.safely _) fun _ => Aside.bind (.safely _) fun _ => .pure _) _
/-- Pads leave the state of the steps as it is. -/
theorem zero_pads (M : List (Party G)) (z σ) (H : List Vals × Stand G × HiddenStore G × Log → ℝ≥0∞) (u : ∀ v σ, H (v, z, σ) = 0) :
    rl k g (M.mapM (padOne l)) (z, σ) H = 0 := by
  induction M generalizing H σ with
  | nil => rw [List.mapM_nil, rl_pure, u]
  | cons j M ih =>
    have one (h σ) (H : Drawn × Stand G × HiddenStore G × Log → ℝ≥0∞) (u : ∀ v σ, H (v, z, σ) = 0) : rl k g (late1 l j h) (z, σ) H = 0 := by
      rw [late1, rl_safely]
      exact (congrArg _ (funext fun _ => u _ _)).trans (avg_const ..)
    rw [List.mapM_cons, padOne]
    simp only [rl_bind, rl_pure]
    exact one _ _ _ fun _ _ => one _ _ _ fun _ _ => ih _ _ fun _ _ => u _ _
theorem enc_all {y y' : Bytes} {t t' : Task G} {a b a' b' : Party G} {h' : Bool} (r : y.length = 64)
    (e : encode ([y, t.part a, t.part b] ++ [le 8 (modulus h)]) = encode ([y', t'.part a', t'.part b'] ++ [le 8 (modulus h')])) :
    y = y' ∧ t.part a = t'.part a' ∧ t.part b = t'.part b' := by
  have pa := part_length (t := t) a; have pb := part_length (t := t) b
  have := Byte.encode_inj _ _ ((Byte.encode_length_le _ fun p m => Byte.small_lt (by
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at m
    rcases m with rfl | rfl | rfl | rfl <;> first | omega | simp [Byte.le_length])).trans_lt
    (Byte.small_lt (by simp [Byte.le_length]; omega))) e
  simp only [List.cons_append, List.nil_append, List.cons.injEq, and_true] at this
  exact ⟨this.1, this.2.1, this.2.2.1⟩
/-- Equal numbers on the wire name the same two parties. -/
theorem ends_eq (hG : G.Ok) {t : Task G} (ok : t.Ok) {a b a' b' : Party G} (ha : a ∈ t.parties) (hb : b ∈ t.parties) (ha' : a' ∈ t.parties)
    (hb' : b' ∈ t.parties) (u : t.part (min a b) = t.part (min a' b')) (v : t.part (max a b) = t.part (max a' b')) :
    a' = a ∧ b' = b ∨ a' = b ∧ b' = a := by
  have lo {a b : Party G} (ha : a ∈ t.parties) (hb : b ∈ t.parties) : In t (min a b) := by
    rcases min_choice a b with e | e <;> rw [e] <;> exact mem_union_left _ ‹_›
  have hi {a b : Party G} (ha : a ∈ t.parties) (hb : b ∈ t.parties) : In t (max a b) := by
    rcases max_choice a b with e | e <;> rw [e] <;> exact mem_union_left _ ‹_›
  exact same_pair.1 ⟨part_inj hG ok (lo ha hb) (lo ha' hb') u, part_inj hG ok (hi ha hb) (hi ha' hb') v⟩
/-- Pads under open keys leave the right store as it is. -/
theorem still_pads {s' : HiddenStore G} (M : List (Party G)) (op : ∀ j ∈ M, Open s' l j) (z T) (H : List Vals × Stand G × HiddenStore G × Tabs G → ℝ≥0∞) (a : ℝ≥0∞)
    (u : ∀ v, H (v, z, s', T) = a) : rr k g x (M.mapM (padOne l)) (z, s', T) H = a := by
  induction M generalizing H with
  | nil => rw [List.mapM_nil, rr_pure, u]
  | cons j M ih =>
    obtain ⟨e, po, o⟩ := op j (by simp)
    have one (h) (H : Drawn × Stand G × HiddenStore G × Tabs G → ℝ≥0∞) (u : ∀ v, H (v, z, s', T) = a) : rr k g x (late1 l j h) (z, s', T) H = a := by
      rw [late1, rr_safely, pad_open po o, fixed_map, avg_map]
      exact (congrArg _ (funext u)).trans (avg_const ..)
    rw [List.mapM_cons, padOne]
    simp only [rr_bind, rr_pure]
    exact one _ _ fun _ => one _ _ fun _ => ih (fun i m => op i (by simp [m])) _ fun _ => u _
end MoulinHelped.Adaptive.OnBytes.Fast.Link
