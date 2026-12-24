import MoulinUnaided.Proof.Whole.Committees.KeyLateAdds
open _root_.Common Common.Coin Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
namespace After
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight} {text seals : Bool}
  {u : Notes N T} {z : B.sight.St} {v : Vault N T} {F F' : Table N T} {H : Bytes → Out} {K : Kem}
  {f : Prf G T} {sk pk : Host N → Bytes} {tab : Slot N → Bytes} {x : B.Q} {a : Aim G T} {e : Given G}

abbrev Tags (y : Ora N T) : Prop := ∃ k e, y = .named k (.echo e)
theorem read_tags (h : Inv g text u z v F) (hF : Ext Tags F F') : Inv g text u z v F' :=
  still h (still_refl h.good) hF (by rintro k r i j ⟨_, _, e⟩; cases e)
    (fun k r => ⟨(by rintro ⟨_, _, e⟩; cases e), (by rintro ⟨_, _, e⟩; cases e)⟩) (by rintro k n d ⟨_, _, e⟩; cases e)
theorem of_pass (h : Inv g text u z v F) {c j t r n d y i} (hI : g.Is z c j t r) (hd : g.root z d = some (t, r))
    (hi : i ∈ (crew t).erase j) (hs : ∀ k, v.key (u.key (.inl r) j i) = .inr k → (k, ⟨n, i, j, d, y⟩) ∈ v.sent) :
    ∃ c', g.Is z c' i t r ∧ v.key (u.key (.inl r) j i) = v.key (u.key (.inl r) i j) ∧ B.sight.logged z i n d y ∧
      (n ≠ .inl .one → g.met z c') := by
  obtain ⟨k, hk, -⟩ := h.named c j t r hI i hi
  obtain ⟨c', t', r', h1, h2, h3, h4, h5, -⟩ := h.sent k _ (hs k hk)
  obtain ⟨rfl, rfl⟩ : t = t' ∧ r = r' := by simpa using hd.symm.trans h2
  exact ⟨c', h1, hk.trans h3.symm, h4, h5⟩
theorem same_post {S : (y : Low B N) → Ground B N → M (y.Reply × Ground B N)} {ι β : Type} [Fintype ι] {p : ι → Lay B N β} (w)
    (hp : ∀ i, Post H S (p i) w fun _ w' => w' = w) : Post H S (family p) w fun _ w' => w' = w :=
  (Post.family (T := fun s s' => s' = s) (P := fun _ _ _ => True) (fun _ => rfl) (fun _ _ _ h h' => h'.trans h) w
    (fun _ _ _ _ _ _ => trivial) fun i _ hs => hs ▸ (hp i).mono fun _ _ h => ⟨h, trivial⟩).mono fun _ _ h => h.1
theorem logged_post (i n d x) (w : Ground B N) : Post H (server K f sk tab seals) (Coin.call (Low.logged i n d x)) w
    fun b w' => w' = w ∧ (b = true ↔ B.sight.logged w.1 i n d x) := Post.call fun o ho => by
  obtain ⟨z, v, F⟩ := w
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
  exact ⟨rfl, by simp⟩
theorem sealed_post (d i j) (w : Ground B N) : Post H (server K f sk tab seals) (Coin.call (Low.sealed d i j)) w fun _ w' => w' = w :=
  Post.call fun o ho => by
    obtain ⟨z, v, F⟩ := w
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 ho
    rfl
theorem logs_post {P : Finset (Party G)} {n d} {y : Party G → T.X} (w : Ground B N)
    (hl : ∀ i ∈ P \ G.C, B.sight.logged w.1 i n d (y i)) : Post H (server K f sk tab seals)
      (family fun i => if i ∈ P \ G.C then do if ¬ (← Coin.call (Low.logged i n d (y i))) = true then svc .lose else pure ()
        else pure ()) w fun _ w' => w' = w := by
  refine same_post _ fun i => ?_
  by_cases hi : i ∈ P \ G.C
  · rw [if_pos hi]
    exact (logged_post _ _ _ _ w).bind fun b w' h' => by
      rw [if_neg (by simpa [h'.2] using hl i hi), h'.1]; exact .pure rfl
  · rw [if_neg hi]; exact .pure rfl
theorem agrees_post {Q : Finset (Party G)} {key : Party G → Party G → ℕ} (w : Ground B N)
    (hk : ∀ a b, a < b → a ∈ Q \ G.C → b ∈ Q \ G.C → w.2.1.key (key a b) = w.2.1.key (key b a)) :
    Post H (server K f sk tab seals) (pairs Q () fun a b => svc (.agree (key a b) (key b a))) w fun _ w' => w' = w :=
  (pairs_post (R := fun s s' => s' = s) (Q := fun _ _ _ _ => True) (fun _ => rfl) (fun _ _ _ h h' => h'.trans h)
    w (fun _ _ _ _ _ _ _ => trivial) fun a b hab ha hb _ hs => hs ▸ (agree_post w (hk a b hab ha hb)).mono
      fun _ _ h => ⟨h, trivial⟩).mono fun _ _ h => h.1
theorem unseal_post (hE : KeepsEcho) (hg : Lawful' H g) (h : Inv g text u z v F) (hA : g.Aims z x (some a)) (ha : g.Aimed z a)
    (ht : Tested g u z v a) {p : Party G → Prop} {rid d} {o : Party G → Dealt} {dec : DecidablePred p} (hp : ∀ i, p i → ∃ c, g.Is z c i a.task rid) :
    Post H (server K f sk tab seals) (do
      let s ← family fun i => if p i then do
        pure (e.seals i - (← svc (.eval (u.key (.inl rid) a.seat i) (.encryption rid i a.seat))) -
          (← if text then Coin.call (Low.sealed d i a.seat) else pure 0)) else pure (o i)
      let (r, done) ← Coin.call (Low.go x (∑ i, s i)); adds K text tab x a e u r done) (z, v, F) fun o w => Safe g text o.2 w := by
  let A : Ora N T → Prop := fun y => ∃ k i j, y = .named k (.encryption rid i j) ∧ ∃ c, g.Is z c i a.task rid
  refine (Post.family (Read.refl A) Read.trans (P := fun _ _ _ => True) _ (fun _ _ _ _ _ _ => trivial) fun i s _ => ?_).bind
    fun vs w hw => ?_
  · by_cases hi : p i
    · rw [if_pos hi]
      refine (eval_post (A := A) s _ _ (by simp) fun k _ => ⟨k, i, a.seat, rfl, hp i hi⟩).bind fun _ s' h1 => ?_
      cases text
      · exact .pure ⟨h1.1, trivial⟩
      · exact (sealed_post _ _ _ _).bind fun _ _ e => .pure ⟨e ▸ h1.1, trivial⟩
    · rw [if_neg hi]; exact .pure ⟨Read.refl _ _, trivial⟩
  obtain ⟨z₂, v₂, F₂⟩ := w
  obtain ⟨⟨e1, e2, hF⟩, -⟩ := hw
  simp only at e1 e2 hF
  subst z₂ v₂
  exact goes_post hE hg (still h (still_refl h.good) hF
    (by rintro k r i j ⟨_, i', j', e, c, hc⟩; cases e; exact (h.ring _ _).2 ⟨c, _, hc⟩)
    (fun k r => ⟨(by rintro ⟨_, _, _, e, -⟩; cases e), (by rintro ⟨_, _, _, e, -⟩; cases e)⟩)
    (by rintro k n d ⟨_, _, _, e, -⟩; cases e)) hA ha ht
theorem moves_test (hE : KeepsEcho) (hg : Lawful' H g) (h : Inv g text u z v F) (hA : g.Aims z x (some a)) (ha : g.Aimed z a)
    {n d y} (hs : a.step = .test n d y) :
    Post H (server K f sk tab seals) (moves K text pk tab x a e u) (z, v, F) fun o w => Safe g text o.2 w := by
  cases hr : u.rid a.run with
  | none => simp only [moves, hs, hr]; exact Post.pure (Or.inr h)
  | some rid =>
  have hI : g.Is z a.run a.seat a.task rid := ⟨ha.born (by simp [hs]), h.rid ▸ hr⟩
  obtain ⟨hd, hm⟩ := ha.test n d y hs rid hI.2
  have hj := (h.own _ _ _ hI.1).2.1
  simp only [moves, hs, hr]
  refine (Post.allM (P := fun i => ∀ k, v.key (u.key (.inl rid) a.seat i) = .inr k →
      (k, ({ name := n, i := i, j := a.seat, d := d, x := y i } : Heard G T)) ∈ v.sent)
    (Read.refl Tags) Read.trans _ _ fun i _ s hs' => ?_).bind fun ok w hw => ?_
  · exact (test_post s _ _ _).mono fun b s' h' => ⟨h'.1, fun hb k hk => by
      have := h'.2 hb k; rw [hs'.2.1] at this; exact this hk⟩
  obtain ⟨z₁, v₁, F₁⟩ := w
  obtain ⟨⟨e1, e2, hF⟩, hb⟩ := hw
  simp only at e1 e2 hF hb
  subst z₁ v₁
  replace h := read_tags h hF
  by_cases h0 : ok = true
  swap
  · rw [if_pos h0]; exact Post.pure (Or.inr (dropped h _))
  rw [if_neg (not_not.2 h0)]
  have pass : ∀ i ∈ ((senders a.task n).erase a.seat) \ G.C, ∃ c', g.Is z c' i a.task rid ∧
      v.key (u.key (.inl rid) a.seat i) = v.key (u.key (.inl rid) i a.seat) ∧ B.sight.logged z i n d (y i) ∧
      (n ≠ .inl .one → g.met z c') := fun i hi => by
    obtain ⟨hi1, hi2⟩ := mem_sdiff.1 hi
    obtain ⟨hne, hi3⟩ := mem_erase.1 hi1
    exact of_pass h hI hd (mem_erase.2 ⟨hne, mem_sdiff.2 ⟨senders_subset _ _ hi3, hi2⟩⟩) (hb h0 i ((mem_sort _).2 hi1))
  have crewOf (i) (hi : i ∈ crew a.task) (hne : i ≠ a.seat) (hs' : senders a.task n = a.task.old ∪ a.task.new) :
      i ∈ ((senders a.task n).erase a.seat) \ G.C := by
    rw [hs']; exact mem_sdiff.2 ⟨mem_erase.2 ⟨hne, (mem_sdiff.1 hi).1⟩, (mem_sdiff.1 hi).2⟩
  have get (hg' : n = .inl .final) (i) (hi : i ∈ crew a.task) : ∃ c, g.Is z c i a.task rid ∧ g.met z c := by
    have hs' : senders a.task n = a.task.old ∪ a.task.new := by subst hg'; rfl
    by_cases hne : i = a.seat
    · exact ⟨a.run, hne ▸ hI, hm (by simp [hg'])⟩
    · obtain ⟨c', h1, -, -, h4⟩ := pass i (crewOf i hi hne hs'); exact ⟨c', h1, h4 (by simp [hg'])⟩
  have agree : ∀ a' b, a' < b → a' ∈ (a.task.old ∪ a.task.new) \ G.C → b ∈ (a.task.old ∪ a.task.new) \ G.C →
      n = .inl .final → v.key (u.key (.inl rid) a' b) = v.key (u.key (.inl rid) b a') := fun b c hbc hb hc hg' => by
    obtain ⟨c₁, h₁, hm₁⟩ := get hg' b hb
    obtain ⟨c₂, h₂, -⟩ := get hg' c hc
    exact same_key h h₁ h₂ hbc.ne' (.inl hm₁)
  have ht : Tested g u z v a := by
    refine ⟨⟨by simp [hs], by simp [hs]⟩, hj, fun d' y' e' => ?_, fun d' y' e' => ?_⟩ <;> rw [hs] at e' <;> cases e'
    · refine ⟨by rw [hI.2]; simp, fun j t r hI' i hi => ?_⟩
      obtain ⟨rfl, rfl⟩ : j = a.seat ∧ t = a.task := by simpa using hI'.1.symm.trans hI.1
      obtain rfl : r = rid := Option.some.inj (hI'.2.symm.trans hI.2)
      obtain ⟨c', h1, h2, -⟩ := pass i (crewOf i (mem_erase.1 hi).2 (mem_erase.1 hi).1 rfl)
      exact ⟨⟨c', h1⟩, h2⟩
    · exact ⟨rid, hI.2, get rfl⟩
  have rest := unseal_post (K := K) (f := f) (sk := sk) (tab := tab) (seals := seals) (e := e) (d := d) hE hg h hA ha ht
    (p := fun i => n = .inl .one ∧ a.seat ∈ a.task.new ∧ i ∈ (a.task.old \ G.C).erase a.seat) (o := e.opened n a.task a.seat)
    (dec := inferInstance) fun i hi => by
      obtain ⟨rfl, -, hi⟩ := hi
      obtain ⟨hne, hi⟩ := mem_erase.1 hi
      exact (pass i (crewOf i (mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.1 hi).1, (mem_sdiff.1 hi).2⟩) hne rfl)).imp fun _ h => h.1
  by_cases htext : text = true
  swap
  · rw [if_neg htext]; exact rest
  rw [if_pos htext]
  refine (logs_post _ fun i hi => (pass i hi).choose_spec.2.2.1).bind fun _ w' e => e ▸ ?_
  by_cases hg' : n = .inl .final
  · rw [if_pos hg']
    exact (agrees_post _ fun b c hbc hb hc => agree b c hbc hb hc hg').bind fun _ w' e => e ▸ rest
  · rw [if_neg hg']; exact rest
theorem moves_other (hE : KeepsEcho) (hg : Lawful' H g) (h : Inv g text u z v F) (hA : g.Aims z x (some a)) (ha : g.Aimed z a)
    (hs : a.step = .other) :
    Post H (server K f sk tab seals) (moves K text pk tab x a e u) (z, v, F) fun o w => Safe g text o.2 w := by
  have hj : a.seat ∈ crew a.task := (h.own _ _ _ (ha.born (by simp [hs]))).2.1
  simp only [moves, hs]
  exact goes_post hE hg h hA ha ⟨⟨by simp [hs], by simp [hs]⟩, hj, by simp [hs], by simp [hs]⟩
end After

theorem keepsLate (hE : KeepsEcho) : KeepsLate := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hg _ _ _ a _ _ _ hs h hA ha => by
  cases e : a.step with
  | test n d y => exact After.moves_test hE hg h hA ha e
  | other => exact After.moves_other hE hg h hA ha e
  | start | first => simp [e] at hs
end MoulinUnaided.Whole.Pairwise.OnHosts
