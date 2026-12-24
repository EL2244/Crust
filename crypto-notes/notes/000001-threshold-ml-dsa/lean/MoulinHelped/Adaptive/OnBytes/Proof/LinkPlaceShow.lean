-- Counterpart under static corruption: `MoulinHelped.Proof.LinkPlaceShow`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkPlaceEasy
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Place
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open Common.Hop (val)
open Common (Game)
open Common.Hop (val_ret val_draw val_ask avg_le_avg fixed_bind fixed_map fixed_pure)
open Common.Hop.Key (avg_bind' avg_comm avg_const avg_mono avg_map)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
open MoulinHelped.Adaptive.OnBytes.Fast.Link
variable {R : Place → Place → Prop} {G : Setup} {ι : Type} {k : Kit G} {g : Fixed} {x : Vault G} {W : Watch G} {z : Stand G} {s : HiddenStore G} {l : Link G}
  {S : Place → Place → Prop} {K : List (SessionId G)} {O : Place → Ent G → Prop} {U D : Place → Prop}

def Agrees (O : Place → Ent G → Prop) (D : Place → Prop) (s : HiddenStore G) (n : ℕ) (l : List Disclosure) : Prop :=
  ∀ e, s.names[n]? = some (.inl e) → (∀ p ∈ l.flatMap (·.points e), s.fixed.lookup p.1 = some p.2) ∧
    ∀ p : Place, p.1 = 2 → p.2.1 = e → (∃ e', O p e') ∨ D p → s.fixed.lookup p = none ∨ p ∈ (l.flatMap (·.points e)).map (·.1)
def Showing (R : Place → Place → Prop) (Fl : Finset (Party G)) (K : List (SessionId G)) (O : Place → Ent G → Prop) (U D : Place → Prop) (s : HiddenStore G) (N : ℕ → Prop) (t : Tri G) : Prop :=
  Core R Fl K O U D t ∧ t.1 = { s with disclosed := t.1.disclosed } ∧ ∀ c ∈ t.1.disclosed.map (·.1), c ∈ s.disclosed.map (·.1) ∨ N c
theorem sim_shows {Fl : Finset (Party G)} {N : ℕ → Prop} (L : List ι) (n : ι → ℕ) (fx : ι → List Disclosure)
    (ag : ∀ i ∈ L, Agrees O D s (n i) (fx i) ∧ ∀ c, s.names[n i]? = some (.inl c) → N c) :
    Sim k g x (List.flatten <$> L.mapM fun i => safely (.disclose (n i) [])) (List.flatten <$> L.mapM fun i => safely (.disclose (n i) (fx i)))
      (Showing R Fl K O U D s N) fun b b' t => b = b' ∧ Showing R Fl K O U D s N t := by
  refine Sim.map ((Sim.mapM L (fun d t => (∀ y ∈ d, y.2.1 = y.2.2) ∧ Showing R Fl K O U D s N t) fun d i r e => Sim.of fun t ⟨a, c, q, w⟩ => ?a).mono
    (fun t p => ⟨by simp, p⟩) ?b)
  case a =>
    obtain ⟨u, v⟩ := ag i (by simp [← e])
    have nm : t.1.names = s.names := by rw [q]
    have fm : t.1.fixed = s.fixed := by rw [q]
    refine (sim_show c (by rw [nm, fm]; exact u)).mono (fun _ h => h) fun b b' t₁ ⟨h1, h2, h3, h4⟩ => ⟨fun y m => ?_, h2, by rw [h3, q], fun c m => ?_⟩
    · rcases List.mem_append.1 m with m | m
      exacts [a y m, by rw [List.mem_singleton.1 m]; exact h1]
    · exact (h4 c m).elim (w c) fun h => .inr (v c (nm ▸ h))
  case b =>
    rintro _ _ t ⟨d, -, rfl, rfl, a, h⟩
    exact ⟨congrArg _ (List.map_congr_left a), h⟩
theorem agree_seed (i : Inv W z s) {e n : ℕ} {a} (kn : W.Knows e l) (ha : z.w.runs[e]? = some a) (hn : n < l.seeds.length) :
    Agrees (Owners z.fallen s W.firsts (padsOf W z.fallen s)) (Pend z.fallen W) s (l.seeds.getD n 0)
      (if true = true ∧ l.ditherSalt ≠ [] then [.dither (l.dither n) l.task.roundingRow (a.own.2 n)] else []) ∧
    ∀ c, s.names[l.seeds.getD n 0]? = some (.inl c) → c ∈ l.seeds := by
  obtain ⟨⟨y, hy, rfl, h1, h2, h3, -, h5⟩, nu⟩ := kn
  have at' : l.seeds[n]? = some (l.seeds.getD n 0) := by rw [List.getD_eq_getElem _ _ hn, List.getElem?_eq_getElem hn]
  generalize l.seeds.getD n 0 = c₀ at at' ⊢
  have at'' : y.2.2.seeds[n]? = some c₀ := by rw [h5, at']
  obtain ⟨sd, nm⟩ := seed_name i hy at''
  have same {l₂} (q : W.seconds.lookup y.1 = some l₂) : l₂.seeds = l.seeds ∧ l₂.task = l.task ∧ l₂.ditherSalt = l.ditherSalt ∧ l₂.dither = l.dither := by
    obtain ⟨⟨y', hy', e', b1, b2, b3, b4⟩, -⟩ := i.dith _ _ q
    obtain rfl := (i.pairs.2 y' hy' y hy).1 e'
    have : l₂.ditherSalt = l.ditherSalt := by rw [nu, q]; rfl
    exact ⟨b4 ▸ h5, b2 ▸ h2, this, funext fun c => by simp only [Link.dither, this, ← b1, ← b2, ← b3, h1, h2, h3]⟩
  refine ⟨fun c hc => ?_, fun c hc => by rw [nm] at hc; cases hc; exact List.mem_of_getElem? at'⟩
  obtain rfl : c₀ = c := by rw [nm] at hc; cases hc; rfl
  refine ⟨fun p m => ?_, fun p two cl pend => .inr ?_⟩
  · split_ifs at m with q
    · cases w : W.seconds.lookup y.1 with
      | none => rw [w] at nu; exact (q.2 nu).elim
      | some l₂ =>
        obtain ⟨b1, b2, -, b4⟩ := same w
        obtain ⟨-, -, a', ha', -, h⟩ := i.dith _ _ w
        obtain rfl := Option.some.inj (ha.symm.trans ha')
        exact h n _ (b1.symm ▸ at') p (by simpa only [b2, b4, List.flatMap_singleton] using m)
    · cases m
  rcases pend with ⟨e', ⟨y', hy', j, m, -, -, -, q⟩ | q⟩ | ⟨e', l₂, w, -, n', c', m, j, lt, rfl⟩ | ⟨w, mw, -, -, wa⟩
  · exact ((i.range y' hy' j m).2.2 _ sd (cl ▸ (pt_two q two).2.1)).elim
  · exact (q.not_two two).elim
  swap
  · exact ((i.wides w mw).2.2.1 y hy (by rw [← wa.inner.2.2.1, cl]; exact List.mem_of_getElem? at'')).elim
  obtain ⟨⟨y', hy', rfl, -, -, -, b4⟩, nn, -⟩ := i.dith _ _ w
  simp only at cl; subst cl
  have ee : y'.1 = y.1 := by_contra fun ne =>
    (i.seeds y hy).2.2 y' hy' ne (List.mem_of_getElem? at'') (b4.symm ▸ List.mem_of_getElem? m)
  obtain ⟨c1, -, c3, c4⟩ := same (ee ▸ w)
  obtain rfl : n' = n := by
    rw [c1] at m
    exact (List.getElem?_inj (List.getElem?_eq_some_iff.1 m).1 (h5 ▸ (i.seeds y hy).1)).1 (m.trans at'.symm)
  rw [if_pos ⟨rfl, c3 ▸ nn (by rw [c1]; exact List.ne_nil_of_length_pos (by omega))⟩, List.flatMap_singleton, c4]
  exact List.mem_map.2 ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 lt, rfl⟩, rfl⟩
theorem mem_stated {i j a c p} : p ∈ (l.told i j a).flatMap (·.points c) ↔ ∃ u h w, (l.streamId i j u h).input = some w ∧
    p = ((2, c, label w.1, encode w.2), .draws (modulus h) (halfOf h (a u)), 0) := by
  simp only [Link.told, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨f, ⟨u, -, rfl | rfl⟩, m⟩ <;> obtain ⟨w, m₀, rfl⟩ := List.mem_map.1 m
    exacts [⟨u, false, w, by simpa using m₀, rfl⟩, ⟨u, true, w, by simpa using m₀, rfl⟩]
  · rintro ⟨u, h, w, q, rfl⟩
    cases h
    exacts [⟨_, ⟨u, by simp [uses], .inl rfl⟩, List.mem_map.2 ⟨w, by simp [q], rfl⟩⟩, ⟨_, ⟨u, by simp [uses], .inr rfl⟩, List.mem_map.2 ⟨w, by simp [q], rfl⟩⟩]
theorem agree_keys (i : Inv W z s) {e : ℕ} {a} (kn : W.Knows e l) (ha : z.w.runs[e]? = some a) {j} (hj : j ∈ l.task.partners l.party) :
    Agrees (Owners z.fallen s W.firsts (padsOf W z.fallen s)) (Pend z.fallen W) s (l.runs j)
      (if true = true then l.told l.party j ((@World.own (Bad.of z.fallen) G z.w a).streams j).1 ++ l.told j l.party ((@World.own (Bad.of z.fallen) G z.w a).streams j).2 else []) ∧
    ∀ c, s.names[l.runs j]? = some (.inl c) → ∃ y ∈ W.firsts, ∃ j ∈ others y.2.2, runOf s y.2.2 j = some (.inl c) := by
  obtain ⟨⟨y, hy, rfl, h1, h2, -, h4, -⟩, -⟩ := kn
  have hj' : j ∈ y.2.2.task.partners y.2.2.party := by rwa [h1, h2]
  have m := partners_others hj'
  have rn : runOf s y.2.2 j = s.names[l.runs j]? := by rw [runOf, if_pos hj', h4]
  have sp (y' : First G) (q : y'.2.2.task = l.task) : y'.2.2.streamId = l.streamId := by funext a b u h; simp only [Link.streamId, q]
  refine ⟨fun c hc => ?_, fun c hc => ⟨y, hy, j, m, rn ▸ hc⟩⟩
  obtain ⟨a', ha', -, h⟩ := i.named y hy
  obtain rfl := Option.some.inj (ha.symm.trans ha')
  obtain ⟨A, hA, t1, t2⟩ := h j m
  rw [if_pos rfl, show (@World.own (Bad.of z.fallen) G z.w a).streams j = A by simp [World.own, hA], List.flatMap_append]
  have told {a b : Party G} {A} (t : Told s y.2.2 j a b A) : ∀ p ∈ (l.told a b A).flatMap (·.points c), s.fixed.lookup p.1 = some p.2 := by
    intro p m
    obtain ⟨u, h, w, q, rfl⟩ := mem_stated.1 m
    have ne : u ≠ .online := by rintro rfl; cases h <;> cases q
    exact (t u h _ ne (by simp [pt, ptOf, ne, rn, hc, sp y h2, q])).1
  refine ⟨fun p q => (List.mem_append.1 q).elim (told (h1 ▸ t1) p) (told (h1 ▸ t2) p), fun p two cl pend => .inr ?_⟩
  rcases pend with ⟨e', ⟨y', hy', j', m', pl', d, -, q⟩ | q⟩ | ⟨e', l₂, w, -, n', c', q, j, lt, rfl⟩ | ⟨w, mw, -, -, wa⟩
  · obtain ⟨-, r, w, q, e⟩ := pt_two q two
    rw [cl] at r e
    have two : y'.2.2.task = l.task ∧ Dir l j e'.2.1 e'.2.2.1 := by
      rcases i.pairs.run hy hy' m m' (.inr pl') (rn ▸ hc) r with ⟨rfl, rfl⟩ | ⟨-, -, b1, b2, rfl⟩
      · exact ⟨h2, by simpa only [Dir, h1] using d⟩
      · exact ⟨by rw [← h2, ← (i.pairs.1 y hy).1, ← (i.pairs.1 y' hy').1, b1], by simpa only [Dir, h1, b2, or_comm] using d⟩
    rw [sp y' two.1] at q
    rw [e, List.map_append, List.mem_append]
    rcases two.2 with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [b1, b2] at q
    exacts [.inl (List.mem_map.2 ⟨_, mem_stated.2 ⟨_, _, w, q, rfl⟩, rfl⟩), .inr (List.mem_map.2 ⟨_, mem_stated.2 ⟨_, _, w, q, rfl⟩, rfl⟩)]
  · exact (q.not_two two).elim
  · obtain ⟨⟨y', hy', -, -, -, -, b4⟩, -⟩ := i.dith _ _ w
    simp only at cl; subst cl
    exact ((i.range y hy _ m).2.2 _ (seed_name i hy' (b4 ▸ q)).1 (rn ▸ hc)).elim
  · exact ((i.range y hy _ m).2.2 _ (i.wides w mw).2.1 (by rw [rn, hc, ← wa.inner.2.2.1, cl])).elim
theorem shown_end (i : Inv W z s) {W' : Watch G} {z' N t} (al : Alike W W') (d : W'.seeded = W.seeded) (kz : Stays z z')
    (h : Showing (Seals z.fallen s W.seals) z.fallen (keysOf W) (Owners z.fallen s W.firsts (padsOf W z.fallen s))
      (fun x => ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q) (Pend z.fallen W) s N t)
    (hN : ∀ c, N c → ∃ y ∈ W.firsts, (∃ j ∈ others y.2.2, runOf s y.2.2 j = some (.inl c)) ∨
      c ∈ y.2.2.seeds ∧ ((W.seconds.lookup y.1).isSome ∨ ∃ a, z'.w.runs[y.1]? = some a ∧ a.wait = none)) : Inv W' z' t.1 ∧ CoreAt W' z'.fallen t.1 t := by
  obtain ⟨c, q, w⟩ := h
  have p : t.1.pairs = s.pairs := by rw [q]
  have n : t.1.names = s.names := by rw [q]
  exact ⟨i.pass al kz.1 kz.2 (p ▸ List.prefix_rfl) (n ▸ List.prefix_rfl) (fun _ _ h => by rwa [q]) (by rw [q]; exact i.counted)
    (fun _ m => .inl (d ▸ m)) (d ▸ List.Subset.refl _) (fun c m => (w c m).imp_right (hN c)) ⟨by rw [q], by rw [q]⟩,
    kz.fallen ▸ CoreAt.pass c (.of_eq p n) ⟨.of_eq p, .of_eq p⟩ (.of_eq p) (.of_eq p) al⟩
theorem goal_audit (l : Link G) (b : Message G) : Goal k g (.audit l b) := fun W z s s' μ lg i c F F' h0 hF => by
  by_cases pl : W.Places z s (.audit l b) []
  swap; · exact rl_zero _ _ fun r => h0 r.1 r.2 fun q => pl q.1
  obtain ⟨e, -, kn, sec, h⟩ := pl
  refine sim_shows (N := (· ∈ l.seeds)) _ _ _ (fun n m => ?_) z lg (s, s', μ) ⟨c, rfl, fun _ => .inl⟩ F F' fun y y' t₁ lg₁ ⟨q, w⟩ => ?_
  · obtain ⟨lt, a, ha, q⟩ := h n ((mem_sort _).1 m)
    simpa only [q, Option.getD_some] using agree_seed i kn ha lt
  · subst q
    obtain ⟨⟨y, hy, rfl, -, -, -, -, h5⟩, -⟩ := kn
    obtain ⟨u, v⟩ := shown_end (W' := W.note z s (.audit l b) _) i ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl (.refl z) w fun c m => ⟨y, hy, .inr ⟨h5 ▸ m, .inl sec⟩⟩
    exact hF _ _ _ _ u v
theorem goal_stop (l : Link G) : Goal k g (.abort l) := fun W z s s' μ lg i c F F' h0 hF => by
  have still {z'} (kz : Stays z z') : F (none, z', s, lg) ≤ avg μ fun T => F' (none, z', s', T) :=
    hF none z' (s, s', μ) lg (i.still ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl kz) (c.still ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ kz)
  cases q : l.runBelow with
  | inr e => simpa only [Vault.answer, q, rl_pure, rr_pure] using still (.refl z)
  | inl e =>
  obtain ⟨y, w, ans, kz, sh⟩ := move_stop e z
  simp only [Vault.answer, q, rl_bind, rr_bind]
  have e1 (H) : rl k g (bare (.move (.abort e))) (z, s, lg) H = H (y, w, s, lg) := by rw [rl_bare, ans]; exact avg_pure ..
  have e2 (T H) : rr k g (.abort l) (bare (.move (.abort e))) (z, s', T) H = H (y, w, s', T) := by
    rw [rr_bare (by simp), ans]; exact avg_pure ..
  refine ((e1 _).trans_le ?_).trans_eq (congrArg _ (funext fun T => (e2 T _).symm))
  cases y with
  | disclosed keys d =>
    obtain ⟨run, ha, rfl, rfl, hw⟩ := sh _ _ rfl
    simp only [seq_eq_bind_map, map_eq_pure_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
    by_cases kn : W.Knows e l
    swap
    · rw [rl_bind]; refine rl_zero _ _ fun r => le_antisymm ?_ zero_le
      rw [rl_bind]; exact rl_zero _ _ fun r => (rl_pure ..).trans (h0 _ _ fun h => kn (h.1 rfl e q))
    have kn' := kn
    obtain ⟨⟨y, hy, rfl, -, -, -, -, h5⟩, -⟩ := kn'
    let N (c : ℕ) := c ∈ l.seeds ∨ ∃ y ∈ W.firsts, ∃ j ∈ others y.2.2, runOf s y.2.2 j = some (.inl c)
    have one := sim_shows (k := k) (g := g) (x := .abort l) (R := Seals z.fallen s W.seals) (Fl := z.fallen) (K := keysOf W) (U := fun x => ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q)
      (N := N) (List.range l.seeds.length) _ _ fun n m =>
      (agree_seed i kn ha (List.mem_range.1 m)).imp_right fun h c q => .inl (h c q)
    have two := sim_shows (k := k) (g := g) (x := .abort l) (R := Seals z.fallen s W.seals) (Fl := z.fallen) (K := keysOf W) (U := fun x => ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q)
      (N := N) (l.task.partners l.party) _ _ fun j m => (agree_keys i kn ha m).imp_right fun h c q => .inr (h c q)
    have both := one.bind (f := fun a => l.discloseKeys false (@World.own (Bad.of z.fallen) G z.w run).streams >>= fun b => pure (some (a ++ b)))
      (f' := fun a => l.discloseKeys true (@World.own (Bad.of z.fallen) G z.w run).streams >>= fun b => pure (some (a ++ b)))
      (Q' := fun r r' t => r = r' ∧ Showing (Seals z.fallen s W.seals) z.fallen (keysOf W) (Owners z.fallen s W.firsts (padsOf W z.fallen s))
        (fun x => ((Pts s W.firsts x ∨ Samp W x) ∨ ∃ e, POwns ∅ s (W.pads.map (·.1)) x e) ∨ ∃ q, Seals ∅ s W.seals x q) (Pend z.fallen W) s N t)
      fun b b' => Sim.of fun t ⟨e, p⟩ => (two.mono (fun t' (q : t' = t) => q ▸ p) fun _ _ _ h => h).bind
        fun b₂ b₂' => Sim.pure fun t ⟨e₂, p⟩ => ⟨by rw [e, e₂], p⟩
    refine both w lg (s, s', μ) ⟨c, rfl, fun _ => .inl⟩ F F' fun r r' t₁ lg₁ ⟨e, p⟩ => ?_
    subst e
    obtain ⟨u, v⟩ := shown_end (W' := W.note z s (.abort l) r) i ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl kz p fun c m => m.elim
      (fun m => ⟨y, hy, .inr ⟨h5 ▸ m, .inr ⟨_, hw, rfl⟩⟩⟩) fun ⟨y, hy, h⟩ => ⟨y, hy, .inl h⟩
    exact hF _ _ _ _ u v
  | _ => simpa only [rl_pure, rr_pure] using still kz
end MoulinHelped.Adaptive.OnBytes.Linking.Place
