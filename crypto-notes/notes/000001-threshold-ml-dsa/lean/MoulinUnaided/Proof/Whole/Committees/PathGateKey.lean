import MoulinUnaided.Proof.Whole.Committees.PathGateRun
open Common Common.Coin
noncomputable section
open Classical Finset
namespace MoulinUnaided.Whole.Pairwise.OnHosts.Path
open MoulinUnaided.Engine.Witness.Walk
open Common (ofCoins Two)
open Common (Layer Nothing)
variable {G : Moulin.Engine.Setup} {T : Kinds} {I Q₀ α β γ ι : Type} {R₀ : Q₀ → Type} {B : Net G T I R₀} {N : Hosts G}
  {Λ : Layer I R₀ α (Public N) Nothing Bool}
  {O : (y : Empty ⊕ Λ.Z) → Two Nothing Λ.V y} {S : Sight B Λ.σ} {K : Kem} {nb : ℕ} {f : Prf G T} {k : Drawn N}
  {a : Aim G T} {x : B.Q} {e : Given G} {u : Notes N T} {rid : T.Sid} {m m' : B.μ} {z z' : Λ.σ} {v : Vault N T} {r : B.R x}
  {done : Done T} {w : Moulin.Engine.Dealt} {s' : St T B Λ}

variable (O) in
def Beneath (B : Net G T I R₀) (x : B.Q) (a : Aim G T) (w : Moulin.Engine.Dealt) (m : B.μ) (z : Λ.σ) (r : B.R x) (done : Done T) (m' : B.μ) (z' : Λ.σ) : Prop :=
  Under O Λ.host (ofCoins (B.aim x m)) z (some a) z ∧ Under O Λ.host (ofCoins (B.go x w m)) z ((r, done), m') z'
variable (hb : Beneath O B x a w m z r done m' z') (h1 : a.run < nb) (h2 : a.run ∉ u.out ∧ #(a.task.old ∪ a.task.new) ≤ 256)
include hb
theorem go_with : Run O S K f k (Coin.call (Low.go x w)) (m, z, v) (r, done) (m', z', v) := Under.call ((walk_inside hb.2).map _)
include h1 h2
theorem layer_with {y} (h : Run O S K f k (moves K true k.pk (k.table · |>.1) x a e u) (m, z, v) y s') :
    Run O S K f k (layer K nb true k.pk (k.table · |>.1) (.go x e) u) (m, z, v) y s' := by
  refine Run.bind (a := some a) (Under.call ((walk_inside hb.1).map _)) ?_
  dsimp only
  rwa [if_neg (not_or.2 ⟨h1.not_ge, not_or.2 ⟨h2.1, h2.2.not_gt⟩⟩)]
theorem meets (hw : w = 0) (hs : a.step = .start) (hd : done = .started) (hr : B.record a.task = none) (hj : (u.host a.seat).isSome)
    (h : ∀ i, Keyed a.task a.seat i → if i ∈ G.C then K.key (e.pk i) else ∃ s ∈ u.slot a.task a.seat i, K.key (k.pk s.slot.1)) :
    ∃ y u', Run O S K f k (layer K nb true k.pk (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u') (m', z', v) ∧
      u'.rings = u.rings ∧ u'.rid = u.rid ∧ u'.out = u.out ∧ (∀ c', c' ≠ a.run → u'.own c' = u.own c') ∧ (u'.host = u.host ∧
      ∀ b, u'.used b = u.used b + #{i ∈ peers a.task a.seat | u.host i = some b}) ∧ ∀ i, Keyed a.task a.seat i →
        (i ∈ G.C → u'.own a.run i = some (.inr (K.enc (e.pk i) (e.seed i)))) ∧
        (i ∉ G.C → ∀ s ∈ u.slot a.task a.seat i, u'.own a.run i = some (.inl s) ∧ y.ct i = (k.table s.slot).1) := by
  subst hw
  let own (i : Moulin.Engine.Party G) : Option (Use N ⊕ Bytes × Block) := if ¬ Keyed a.task a.seat i then none else
    if i ∈ G.C then some (.inr (K.enc (e.pk i) (e.seed i))) else (u.slot a.task a.seat i).map .inl
  refine ⟨{ ct := fun i => (own i).elim [] (·.elim (k.table ·.slot |>.1) (·.1)) }, { u with
    own := Function.update u.own a.run own
    used := fun b => u.used b + #{i ∈ peers a.task a.seat | u.host i = some b} }, layer_with hb h1 h2 ?_, rfl, rfl, rfl,
    fun c' ne => Function.update_of_ne ne _ _, ⟨rfl, fun _ => rfl⟩, fun i hi => ⟨fun q => by simp [own, hi, q], fun q z hz => ?_⟩⟩
  · simp only [moves, hs]
    rw [if_pos ⟨hj, h, by simp [hr]⟩]
    refine (go_with hb).bind ?_
    simp only [adds, hd]
    exact .pure _
  · simp [own, hi, q, (Option.mem_def.1 hz)]
theorem derives {label κ b} (hw : w = 0) (hs : a.step = .first rid label) (hd : ∃ n d y, done = .echo n d y)
    (hr : u.rings (.inl rid, a.seat) = none) (hj : v.host a.seat = some b) (ho : ∀ i ∈ (a.task.old ∪ a.task.new).erase a.seat,
      Keyed a.task a.seat i ∧ ((i ∈ G.C ∧ ∃ own, u.own a.run i = some (.inr own) ∧ κ i = keyAt K f (k.sk b) a.seat i own label (e.ct i)) ∨
      ∃ s, u.own a.run i = some (.inl s) ∧ s.sender = a.seat ∧ s.receiver = i ∧ v.host i = some s.slot.1 ∧
        κ i = keyAt K f (k.sk b) a.seat i (k.table s.slot) label (e.ct i))) (hc : ∀ i, Keyed a.task a.seat i → K.ct (e.ct i)) :
    ∃ y u' v', Run O S K f k (layer K nb true k.pk (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u') (m', z', v') ∧
      v'.mark = v.mark ∧ v.keys <+: v'.keys ∧ Holds u' v' rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ ∧
      Echoes f a κ rid (S.sealed z') done y ∧ u'.rid = Function.update u.rid a.run rid ∧ u'.out = u.out ∧ u'.own = u.own ∧
      ∀ w, w ≠ (.inl rid, a.seat) → u'.rings w = u.rings w := by
  subst hw
  obtain ⟨ring, s₁, r₁, l₁, q₁⟩ := run_family (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v)) (Rel := Grown)
    (fun _ => ⟨List.prefix_rfl, rfl, rfl, rfl⟩)
    (fun _ _ _ a b => ⟨a.1.trans b.1, b.2.1.trans a.2.1, b.2.2.1.trans a.2.2.1, b.2.2.2.trans a.2.2.2⟩)
    (P := fun i b s => i ∈ (a.task.old ∪ a.task.new).erase a.seat → b < s.2.2.keys.length ∧ s.2.2.key b = .inl (κ i))
    (p := fun i => match (if Keyed a.task a.seat i then u.own a.run i else none) with
      | some (.inl s) => svc (.pair s label (e.ct i))
      | some (.inr own) => if h : i ∈ G.C then svc (.pairC a.seat ⟨i, h⟩ own label (e.ct i)) else pure 0
      | none => pure ((B.record a.task).elim 0 fun no => u.key (.inr no) a.seat i))
    (fun i b s s' h l hi => by
      obtain ⟨t, e⟩ := l.1
      refine ⟨(h hi).1.trans_le l.1.length_le, Eq.trans ?_ (h hi).2⟩
      simp only [Vault.key, ← e, List.getD_append _ _ _ _ (h hi).1])
    fun i s l => by
      have host : s.2.2.host = v.host := congrArg Prod.snd l.2.1
      by_cases hi : i ∈ (a.task.old ∪ a.task.new).erase a.seat
      swap
      · rw [if_neg fun q => hi (mem_erase.2 ⟨q.1, q.2.1⟩)]
        exact ⟨_, _, .pure _, ⟨List.prefix_rfl, rfl, rfl, rfl⟩, fun h => absurd h hi⟩
      obtain ⟨kd, ⟨q, own, e₁, e₂⟩ | ⟨y, e₁, e₂, e₃, e₄, e₅⟩⟩ := ho i hi <;> rw [if_pos kd, e₁] <;> dsimp only
      · rw [dif_pos q]
        exact ⟨_, _, run_pairC ⟨i, q⟩ own label _ (host ▸ hj), ⟨List.prefix_append _ _, rfl, rfl, rfl⟩, fun _ =>
          ⟨by simp, by simp [Vault.key, e₂]⟩⟩
      · exact ⟨_, _, run_pair y label _ (b := b) (by rw [host, e₂, hj]) (by rw [host, e₃, e₄]), ⟨List.prefix_append _ _, rfl, rfl, rfl⟩,
          fun _ => ⟨by simp, by simp [Vault.key, e₂, e₃, e₅]⟩⟩
  let u₁ : Notes N T := { u.keep (.inl rid) (Function.update (fun _ => none) a.seat ring) with
    rid := Function.update u.rid a.run rid }
  have key (i) : u₁.key (.inl rid) a.seat i = ring i := by simp [u₁, Notes.key, Notes.keep, hr]
  have held : Holds u₁ s₁.2.2 rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ := fun i hi => key i ▸ q₁ i hi
  obtain ⟨y, ⟨m₂, z₂, v'⟩, r₂, l₂, q₂⟩ := run_adds (O := O) (S := S) (K := K) (f := f) (k := k) (x := x) (e := e) (r := r)
    (u := u₁) (Function.update_self ..) (.inr hd) held
  obtain rfl : m₂ = m' := l₂.2.2.1.trans l₁.2.2.1
  obtain rfl : z₂ = z' := l₂.2.2.2.trans l₁.2.2.2
  refine ⟨y, u₁, v', layer_with hb h1 h2 ?_, l₂.2.1.trans l₁.2.1, l₂.1 ▸ l₁.1,
    fun i hi => ⟨l₂.1 ▸ (held i hi).1, (l₂.key _).trans (held i hi).2⟩, (show s₁.2.1 = z₂ from l₁.2.2.2) ▸ q₂, rfl, rfl, rfl, fun w hw => ?_⟩
  · simp only [moves, hs]
    rw [if_neg (not_not.2 hc)]
    refine (go_with hb).bind ?_
    dsimp only
    rw [if_neg (by obtain ⟨_, _, _, rfl⟩ := hd; simp)]
    exact r₁.bind r₂
  · obtain ⟨w, b⟩ := w
    by_cases e : w = .inl rid
    · subst e
      have : b ≠ a.seat := fun e => hw (e ▸ rfl)
      simp [u₁, Notes.keep, Function.update_of_ne this]
    · simp [u₁, Notes.keep, e]
omit hb h1 h2 in
variable (S f a e u rid m z v w) in
def Fits (κ : Moulin.Engine.Party G → Block) : Prop := a.step = .other ∧ w = 0 ∨ ∃ n d y, a.step = .test n d y ∧
  (∀ i ∈ (senders a.task n).erase a.seat, e.tags i = f (κ i) (.echo ⟨n, i, a.seat, d, y i⟩) ∧ (i ∉ G.C → S.logged (m, z) i n d (y i))) ∧
  (n = .inl .one → ∀ i ∈ (a.task.old \ G.C).erase a.seat, e.seals i = S.sealed z d i a.seat + f (κ i) (.encryption rid i a.seat)) ∧
  (n = .inl .final → ∀ b ∈ (a.task.old ∪ a.task.new) \ G.C, ∀ c ∈ (a.task.old ∪ a.task.new) \ G.C, b ≠ c →
    v.key (u.key (.inl rid) b c) = v.key (u.key (.inl rid) c b)) ∧ w = ∑ i, e.opened n a.task a.seat i
theorem mixes {κ} (hr : u.rid a.run = some rid) (h : Holds u v rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ)
    (hs : Fits S f a e u rid m z v w κ) {P : Option (B.R x × Shown G) × Notes N T → St T B Λ → Prop}
    (fin : ∀ v₁, Even (m, z, v) (m, z, v₁) → ∃ y s', Run O S K f k (adds K true (k.table · |>.1) x a e u r done) (m', z', v₁) y s' ∧ P y s') :
    ∃ y s', Run O S K f k (layer K nb true k.pk (k.table · |>.1) (.go x e) u) (m, z, v) y s' ∧ P y s' := by
  rcases hs with ⟨hs, rfl⟩ | ⟨n, d, y, hs, ht, hz, hg, rfl⟩
  · obtain ⟨y, s', r, q⟩ := fin v (.refl _)
    refine ⟨y, s', layer_with hb h1 h2 ?_, q⟩
    simp only [moves, hs]
    exact (go_with hb).bind r
  have sub := ((seats_hold G a.task).2.2.1 n).1
  obtain ⟨_, s₁, r₁, l₁, -⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m, z, v)) (P := fun _ _ => True) (p := fun i =>
      if i ∈ (senders a.task n).erase a.seat \ G.C then do
        if ¬ (← Coin.call (Low.logged i n d (y i))) then svc .lose else pure () else pure ()) fun i s l => by
    split
    · next hi =>
      exact ⟨_, s, (run_logged (by rw [l.2.2.1, l.2.2.2]; exact (ht i (mem_sdiff.1 hi).1).2 (mem_sdiff.1 hi).2)).bind (.pure _), .refl _, trivial⟩
    · exact ⟨_, s, .pure _, .refl _, trivial⟩
  have rest (s : St T B Λ) (l : Even (m, z, v) s) := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s)
      (P := fun i b => b = e.opened n a.task a.seat i)
      (p := fun i => if n = .inl .one ∧ a.seat ∈ a.task.new ∧ i ∈ (a.task.old \ G.C).erase a.seat then do
        pure (e.seals i - (← svc (.eval (u.key (.inl rid) a.seat i) (.encryption rid i a.seat))) -
          (← Coin.call (Low.sealed d i a.seat))) else pure (e.opened n a.task a.seat i)) fun i s' l' => by
    split
    · next hi =>
      obtain ⟨b, s₃, r, l₃, q⟩ := run_eval (O := O) (S := S) (K := K) (f := f) (k := k) (u.key (.inl rid) a.seat i) (.encryption rid i a.seat) s'
      refine ⟨_, s₃, r.bind ((run_sealed ..).bind (.pure _)), l₃, ?_⟩
      rw [q _ ((l'.key _).trans ((l.key _).trans (h i (erase_subset_erase _ (sdiff_subset.trans subset_union_left) hi.2.2)).2)),
        hz hi.1 i hi.2.2, l₃.2.2.2, l'.2.2.2, l.2.2.2, Given.opened,
        if_neg fun q => (mem_sdiff.1 (mem_erase.1 hi.2.2).2).2 (mem_inter.1 q.2.2).2]
      exact (congrArg (· - _) (add_sub_cancel_right _ _)).trans (sub_self _)
    · exact ⟨_, _, .pure _, .refl _, rfl⟩
  have all := run_allM (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m, z, v)) (l := ((senders a.task n).erase a.seat).sort (· ≤ ·))
    (p := fun i => svc (.test (u.key (.inl rid) a.seat i) ⟨n, i, a.seat, d, y i⟩ (e.tags i))) fun i hi => by
      have hi := (mem_sort _).1 hi
      rw [(ht i hi).1]
      exact run_test (h i (erase_subset_erase _ sub hi)).2 _
  by_cases g : n = .inl .final
  · obtain ⟨_, s₂, r₂, l₂, -⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s₁) (P := fun _ _ => True) (p := fun b => Moulin.Engine.family fun c =>
        if b < c ∧ b ∈ (a.task.old ∪ a.task.new) \ G.C ∧ c ∈ (a.task.old ∪ a.task.new) \ G.C then
          svc (.agree (u.key (.inl rid) b c) (u.key (.inl rid) c b)) else pure ()) fun b s₁' h₁ => by
      obtain ⟨t, s₂, r, l, -⟩ := run_even (O := O) (S := S) (K := K) (f := f) (k := k) (s := s₁') (P := fun _ _ => True) (p := fun c =>
          if b < c ∧ b ∈ (a.task.old ∪ a.task.new) \ G.C ∧ c ∈ (a.task.old ∪ a.task.new) \ G.C then
            svc (.agree (u.key (.inl rid) b c) (u.key (.inl rid) c b)) else pure ()) fun c s₂ h₂ => by
        split
        · next q =>
          have l' := Even.trans _ _ _ l₁ (.trans _ _ _ h₁ h₂)
          obtain ⟨s', r, l''⟩ := run_agree (O := O) (S := S) (K := K) (f := f) (k := k) (s := s₂)
            ((l'.key _).trans ((hg g b q.2.1 c q.2.2 q.1.ne).trans (l'.key _).symm))
          exact ⟨_, s', r, l'', trivial⟩
        · exact ⟨_, _, .pure _, .refl _, trivial⟩
      exact ⟨t, s₂, r, l, trivial⟩
    obtain ⟨t, ⟨m₃, z₃, v₃⟩, r₃, l₃, q₃⟩ := rest s₂ (.trans _ _ _ l₁ l₂)
    have l := Even.trans _ _ _ (.trans _ _ _ l₁ l₂) l₃
    obtain ⟨rfl, rfl⟩ : m₃ = m ∧ z₃ = z := l.2.2
    obtain ⟨y, s', r, q⟩ := fin v₃ l
    refine ⟨y, s', layer_with hb h1 h2 ?_, q⟩
    simp only [moves, hs, hr]
    refine all.bind ?_
    simp only [not_true, if_false, if_true, if_pos g]
    refine r₁.bind (r₂.bind (r₃.bind ?_))
    rw [funext q₃]
    exact (go_with hb).bind r
  · obtain ⟨t, ⟨m₃, z₃, v₃⟩, r₃, l₃, q₃⟩ := rest s₁ l₁
    have l := Even.trans _ _ _ l₁ l₃
    obtain ⟨rfl, rfl⟩ : m₃ = m ∧ z₃ = z := l.2.2
    obtain ⟨y, s', r, q⟩ := fin v₃ l
    refine ⟨y, s', layer_with hb h1 h2 ?_, q⟩
    simp only [moves, hs, hr]
    refine all.bind ?_
    simp only [not_true, if_false, if_true, if_neg g]
    refine r₁.bind (r₃.bind ?_)
    rw [funext q₃]
    exact (go_with hb).bind r
theorem goes_on {κ} (hr : u.rid a.run = some rid) (h : Holds u v rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ)
    (hs : Fits S f a e u rid m z v w κ) (hd : done = .nothing ∨ ∃ n d y, done = .echo n d y) :
    ∃ y v', Run O S K f k (layer K nb true k.pk (k.table · |>.1) (.go x e) u) (m, z, v) (some (r, y), u) (m', z', v') ∧
      v'.keys = v.keys ∧ v'.mark = v.mark ∧ Echoes f a κ rid (S.sealed z') done y := by
  obtain ⟨_, ⟨m₁, z₁, v'⟩, p, y, rfl, rfl, rfl, q⟩ := mixes (K := K) (k := k) hb h1 h2 hr h hs (P := fun o t => ∃ y, o = (some (r, y), u) ∧
      t.1 = m' ∧ t.2.1 = z' ∧ t.2.2.keys = v.keys ∧ t.2.2.mark = v.mark ∧ Echoes f a κ rid (S.sealed z') done y) fun v₁ l => by
    obtain ⟨y, t, p, l', q⟩ := run_adds (O := O) (S := S) (K := K) (f := f) (k := k) (s := (m', z', v₁)) (x := x) (e := e) (r := r) hr hd
      fun i hi => ⟨l.1 ▸ (h i hi).1, (l.key _).trans (h i hi).2⟩
    exact ⟨_, t, p, y, rfl, l'.2.2.1, l'.2.2.2, l'.1.trans l.1, l'.2.1.trans l.2.1, q⟩
  exact ⟨y, v', p, q⟩
theorem goes_in {κ no} (hr : u.rid a.run = some rid) (h : Holds u v rid a.seat (· ∈ (a.task.old ∪ a.task.new).erase a.seat) κ)
    (hs : Fits S f a e u rid m z v w κ) (hd : done = .gated no) : ∃ π u' v',
    Run O S K f k (layer K nb true k.pk (k.table · |>.1) (.go x e) u) (m, z, v)
      (some ((S.refit x a.task none π (r, z')).1, {}), u') (m', (S.refit x a.task none π (r, z')).2, v') ∧ v'.mark = v.mark := by
  obtain ⟨_, _, p, π, u', v', rfl, rfl, q⟩ := mixes (K := K) (k := k) hb h1 h2 hr h hs (P := fun o t => ∃ π u' v',
      o = (some ((S.refit x a.task none π (r, z')).1, {}), u') ∧ t = (m', (S.refit x a.task none π (r, z')).2, v') ∧
      v'.mark = v.mark) fun v₁ l => by
    obtain ⟨π, u', v', p, q⟩ := run_gated (O := O) (S := S) (K := K) (f := f) (k := k) (x := x) (e := e) (r := r) (m := m') (z := z')
      (v := v₁) (no := no) hr
    exact ⟨_, _, hd ▸ p, π, u', v', rfl, rfl, q.trans l.2.1⟩
  exact ⟨π, u', v', p, q⟩
end MoulinUnaided.Whole.Pairwise.OnHosts.Path
