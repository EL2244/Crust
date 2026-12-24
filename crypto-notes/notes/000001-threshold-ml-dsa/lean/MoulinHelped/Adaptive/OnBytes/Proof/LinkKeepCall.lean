-- Counterpart under static corruption: `MoulinHelped.Proof.LinkKeepCall`.
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepFirm
import MoulinHelped.Adaptive.OnBytes.Proof.LinkKeepLogic
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Linking.Keep
open Classical Finset Function Shared.Games Moulin.Proof Common
attribute [local instance] noBad
variable {G : Setup} {k : Kit G} {g : Fix'} {s : Wires G} {σ σ' σ'' : Mach G}

variable (k g) in
structure Still₀ (s : Wires G) (σ σ' : Mach G) : Prop where
  (inv : Inv k g s σ') (grows : Grows s σ s σ') (z : σ'.1.1 = σ.1.1) (firsts : σ'.2.firsts = σ.2.firsts) (seconds : σ'.2.seconds = σ.2.seconds)
  (wides : σ'.2.wides = σ.2.wides) (pads : σ'.2.pads = σ.2.pads)
variable (k g) in
structure Still (s : Wires G) (σ σ' : Mach G) : Prop extends Still₀ k g s σ σ' where (seals : σ'.2.seals = σ.2.seals)
theorem Still.refl (i : Inv k g s σ) : Still k g s σ σ := ⟨⟨i, .refl _ _, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
theorem Still₀.trans (a : Still₀ k g s σ σ') (b : Still₀ k g s σ' σ'') : Still₀ k g s σ σ'' :=
  ⟨b.inv, a.grows.trans b.grows, b.z.trans a.z, b.firsts.trans a.firsts, b.seconds.trans a.seconds, b.wides.trans a.wides, b.pads.trans a.pads⟩
theorem Still.trans (a : Still k g s σ σ') (b : Still k g s σ' σ'') : Still k g s σ σ'' := ⟨a.toStill₀.trans b.toStill₀, b.seals.trans a.seals⟩
theorem Still₀.fl (a : Still₀ k g s σ σ') : fl σ' = fl σ := congrArg (·.fallen) a.z
theorem Still.fl (a : Still k g s σ σ') : fl σ' = fl σ := a.toStill₀.fl
theorem note_pads {x : Vault G} {y : x.Reply} (d : Does k g x σ y σ') (h : shortOf x = none) : σ'.2.pads = σ.2.pads := by
  rw [d.2]; simp only [Watch.note, h]; rfl
theorem note_seals {x : Vault G} {y : x.Reply} (d : Does k g x σ y σ') (h : ¬ x matches .owed _) : σ'.2.seals = σ.2.seals := by
  rw [d.2]
  cases x with
  | owed => simp at h
  | step l r p => simp only [Watch.note]; cases l.runBelow <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> split_ifs <;> rfl
  | sec x f => cases x <;> rfl
  | _ => rfl
theorem grows_aside (s : Wires G) (z : σ'.1.1 = σ.1.1) (firsts : σ.2.firsts ⊆ σ'.2.firsts) (seen : σ.2.seen ⊆ σ'.2.seen)
    (seeded : σ.2.seeded ⊆ σ'.2.seeded) (hashes : (lg σ).hashes ⊆ (lg σ').hashes) (kems : (sh σ).kems <+: (sh σ').kems)
    (pairs : (sh σ).pairs <+: (sh σ').pairs) (names : (sh σ).names <+: (sh σ').names) (cts : (sh σ).cts <+: (sh σ').cts)
    (edges : (sh σ).edges ⊆ (sh σ').edges) (made : (sh σ).made ⊆ (sh σ').made)
    (caps : (sh σ).caps <+: (sh σ').caps := by exact List.prefix_rfl) (namesOf : (sh σ).namesOf <+: (sh σ').namesOf := by exact List.prefix_rfl)
    (tried : (lg σ).tried ⊆ (lg σ').tried := by exact fun _ m => m) : Grows s σ s σ' := by
  have w : wd σ' = wd σ := congrArg (·.w) z
  have t : lt σ' = lt σ := congrArg (·.s) z
  have f : fl σ' = fl σ := congrArg (·.fallen) z
  exact ⟨hashes, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => m, fun _ m => .inl m, fun _ _ m => m, kems, pairs, names, cts,
    edges, made, firsts, seen, seeded, w ▸ fun _ m => m, t ▸ fun _ m => m, w ▸ List.prefix_rfl,
    fun _ a m => ⟨a, w ▸ m, rfl, rfl, fun _ m => m⟩, f ▸ fun _ m => m, caps, namesOf, tried⟩
theorem still_of₀ (i : Inv k g s σ) (h : Grows s σ s σ') (z : σ'.1.1 = σ.1.1) (f : σ'.2.firsts = σ.2.firsts)
    (e : σ'.2.seconds = σ.2.seconds) (F : Firm k g s σ') (w : σ'.2.wides = σ.2.wides := by exact rfl) (pd : σ'.2.pads = σ.2.pads := by exact rfl) :
    Still₀ k g s σ σ' :=
  ⟨⟨F, fun l m => (i.2 l m).mono i.1 h (fun _ _ _ => ⟨by unfold wd; rw [z], by rw [e]⟩) (fun _ _ => by unfold lt; rw [z])
    (fun _ _ => by unfold lt; rw [z]) (fun _ _ _ => by rw [w]) (congrArg (·.fallen) z)⟩, h, z, f, e, w, pd⟩
theorem still_of (i : Inv k g s σ) (h : Grows s σ s σ') (z : σ'.1.1 = σ.1.1) (f : σ'.2.firsts = σ.2.firsts)
    (e : σ'.2.seconds = σ.2.seconds) (F : Firm k g s σ') (w : σ'.2.wides = σ.2.wides := by exact rfl) (pd : σ'.2.pads = σ.2.pads := by exact rfl)
    (sl : σ'.2.seals = σ.2.seals := by exact rfl) : Still k g s σ σ' := ⟨still_of₀ i h z f e F w pd, sl⟩
theorem note_calm {x : Vault G} {y : x.Reply} (c : Calm σ) (p : σ.2.Places σ.1.1 (sh σ) x y) (q : σ.2.Steps σ.1.1 x) :
    (σ.2.note σ.1.1 (sh σ) x y).misplaced = false ∧ (σ.2.note σ.1.1 (sh σ) x y).misstep = false := by
  simp [Watch.note, c.2.1, c.2.2, p, q]
def Idle : Vault G → Prop
  | .ora _ | .count | .look | .audit .. | .sec (.ask _) _ | .sec (.hedge ..) _ | .sec (.commitHash ..) _ | .sec (.check ..) _
  | .sec (.refused ..) _ | .peek .. => True
  | _ => False
theorem idle_eq {x : Vault G} {y : x.Reply} (x0 : Idle x) (d : Does k g x σ y σ') : σ'.1 = σ.1 ∧ σ'.2.firsts = σ.2.firsts ∧
    σ'.2.seconds = σ.2.seconds ∧ σ'.2.seen = σ.2.seen ∧ σ'.2.seeded = σ.2.seeded ∧ σ'.2.out = σ.2.out ∧ σ'.2.wides = σ.2.wides := by
  obtain ⟨a, b⟩ := d; rw [b]
  rcases x with _ | _ | _ | _ | _ | _ | _ | _ | ⟨x, _⟩ | _ | _ | _ | _ <;> try exact x0.elim
  exacts [⟨a, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨a.1, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨a.1, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨a, rfl, rfl, rfl, rfl, rfl, rfl⟩, by
    cases x <;> try exact x0.elim
    all_goals exact ⟨Prod.ext a.1 (Prod.ext (by first | exact a.2.1.1 | exact a.2.1) a.2.2), rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨a, rfl, rfl, rfl, rfl, rfl, rfl⟩]
theorem still_idle {x : Vault G} {y : x.Reply} (i : Inv k g s σ) (x0 : Idle x) (d : Does k g x σ y σ')
    (p : σ.2.Places σ.1.1 (sh σ) x y := by trivial) : Still k g s σ σ' := by
  obtain ⟨a, b, c, e, f, o, w⟩ := idle_eq x0 d
  have q : σ.2.Steps σ.1.1 x := by rcases x with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ <;> first | trivial | exact x0.elim
  have pd := note_pads d (by cases x <;> first | rfl | exact x0.elim)
  have sl := note_seals d (by cases x <;> first | exact x0.elim | simp)
  have n := note_calm i.1.calm p q
  rcases σ' with ⟨_, μ⟩; obtain rfl := a
  have h : Grows s σ s (σ.1, μ) := grows_aside s rfl (b ▸ fun _ m => m) (e ▸ fun _ m => m) (f ▸ fun _ m => m) (fun _ m => m)
    List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl (fun _ m => m) fun _ m => m
  exact still_of i h rfl b c (i.1.grow h ⟨i.1.calm.1, d.2 ▸ n⟩ (names := .inl ⟨rfl, f⟩) (firsts := fun _ m => .inl (b ▸ m))
    (seconds := fun _ m => .inl (c ▸ m)) (fell := .inl ⟨rfl, rfl, rfl, f, o, w, fun _ m => m⟩) (pads := fun _ m => .inl (pd ▸ m)) (seals := fun _ m => .inl (sl ▸ m))
    (sealed := fun _ m => .inl (sl ▸ m))) w pd sl
theorem ok_idle {x : Vault G} (i : Inv k g s σ) (x0 : Idle x) (p : ∀ y, σ.2.Places σ.1.1 (sh σ) x y := by intro; trivial) :
    Ok k g (down x) s σ fun y s' σ' => s' = s ∧ Still k g s σ σ' ∧ σ'.1 = σ.1 ∧ Goes k g x σ.1 y σ'.1 :=
  ok_down (fun y _ d _ => ⟨rfl, still_idle i x0 d (p y), (idle_eq x0 d).1, d.1⟩) fun _ => i.1.calm.1
theorem ok_owed {l : Link G} (i : Inv k g s σ) (p : σ.2.Seals σ.1.1 (sh σ) l) (u : SealOk σ l)
    (v : ∃ y ∈ σ.2.firsts, y.1 = l.first) :
    Ok k g (down (.owed l)) s σ fun _ s' σ' => s' = s ∧ Still₀ k g s σ σ' ∧ σ'.1 = σ.1 := ok_down (fun y σ' d _ => by
  have n := note_calm (x := .owed l) (y := y) i.1.calm p trivial
  rcases σ' with ⟨z, μ⟩; obtain ⟨a, b⟩ := d; obtain rfl : z = σ.1 := a; obtain rfl : μ = _ := b
  have h : Grows s σ s (σ.1, σ.2.note σ.1.1 σ.1.2.1 (.owed l) y) := grows_aside s rfl (fun _ m => m) (fun _ m => m) (fun _ m => m) (fun _ m => m)
    List.prefix_rfl List.prefix_rfl List.prefix_rfl List.prefix_rfl (fun _ m => m) fun _ m => m
  exact ⟨rfl, still_of₀ i h rfl rfl rfl (i.1.grow h ⟨i.1.calm.1, n⟩
    (seals := fun l' m => (List.mem_cons.1 m).elim (fun e => .inr (by rw [e]; exact u)) .inl)
    (sealed := fun l' m => (List.mem_cons.1 m).elim (fun e => .inr (by rw [e]; exact v)) .inl)), rfl⟩) fun _ => i.1.calm.1
theorem still_sec {x : SecretCall G} {ok} {y : x.Reply} (i : Inv k g s σ) (d : Does k g (.sec x ok) σ y σ')
    (x0 : x ≠ .seed ∧ x ≠ .nonce ∧ ∀ n b y, x ≠ .commitHash n b y := by simp) : σ'.1.1 = σ.1.1 ∧ σ'.2.firsts = σ.2.firsts ∧ σ'.2.seconds = σ.2.seconds ∧
    σ'.2.seen = σ.2.seen ∧ σ'.2.seeded = σ.2.seeded ∧ (σ'.2.misplaced = false ∧ σ'.2.misstep = false) ∧ σ'.2.out = σ.2.out ∧ σ'.2.wides = σ.2.wides := by
  have n := note_calm (x := .sec x ok) (y := y) i.1.calm (by cases x <;> first | trivial | exact (x0.2.2 _ _ _ rfl).elim) trivial
  rw [d.2]; refine ⟨d.1.1, ?_, ?_, ?_, ?_, n, ?_, ?_⟩ <;> cases x <;> first | rfl | simp at x0
theorem sec_grows {x : SecretCall G} {ok} {y : x.Reply} (i : Inv k g s σ) (d : Does k g (.sec x ok) σ y σ')
    (hashes : (lg σ).hashes ⊆ (lg σ').hashes := by exact fun _ m => m) (kems : (sh σ).kems <+: (sh σ').kems := by exact List.prefix_rfl)
    (pairs : (sh σ).pairs <+: (sh σ').pairs := by exact List.prefix_rfl) (names : (sh σ).names <+: (sh σ').names := by exact List.prefix_rfl)
    (cts : (sh σ).cts <+: (sh σ').cts := by exact List.prefix_rfl) (edges : (sh σ).edges ⊆ (sh σ').edges := by exact fun _ m => m)
    (made : (sh σ).made ⊆ (sh σ').made := by exact fun _ m => m)
    (caps : (sh σ).caps <+: (sh σ').caps := by exact List.prefix_rfl) (namesOf : (sh σ).namesOf <+: (sh σ').namesOf := by exact List.prefix_rfl)
    (tried : (lg σ).tried ⊆ (lg σ').tried := by exact fun _ m => m) (x0 : x ≠ .seed ∧ x ≠ .nonce ∧ ∀ n b y, x ≠ .commitHash n b y := by simp) :
    Grows s σ s σ' := by
  obtain ⟨z, b, c, e, f, n⟩ := still_sec i d x0
  exact grows_aside s z (fun _ m => b ▸ m) (fun _ m => e ▸ m) (fun _ m => f ▸ m) hashes kems pairs names cts edges made caps namesOf tried
theorem sec_still {x : SecretCall G} {ok} {y : x.Reply} (i : Inv k g s σ) (d : Does k g (.sec x ok) σ y σ') (h : Grows s σ s σ')
    (bad : (lg σ').bad = false)
    (hashes : ∀ x ∈ (lg σ').hashes, x ∈ (lg σ).hashes ∨ x.2 = List.ofFn (n := 64) (g (.inr (.pub (.hash x.1)))) := by exact fun _ m => .inl m)
    (kems : (sh σ').kems = (sh σ).kems ∨ ∀ (n n' a : ℕ), (sh σ').kems[n]? = some (.inl a) → (sh σ').kems[n']? = some (.inl a) →
      n = n' ∧ a < (sh σ').cts.length := by exact .inl rfl)
    (edges : (sh σ').edges = (sh σ).edges ∨ (((sh σ').edges.map (·.1.1)).Nodup ∧ ∀ e ∈ (sh σ').edges, e ∈ (sh σ).edges ∨ EdgeOk k s σ' e) ∧
      ∀ a x c y, ((a, x), .inl c, y) ∈ (sh σ').edges → ((c, y), .inl a, x) ∉ (sh σ').edges := by exact .inl rfl)
    (opened : ∀ x ∈ (lg σ').opened, x ∈ (lg σ).opened ∨ OpenOk s σ' x := by exact fun _ m => .inl m)
    (names : (sh σ').made = (sh σ).made ∨ ∀ x ∈ (sh σ').made, x.2 < (sh σ').names.length ∧
      x.2 ∉ σ.2.seeded ∧ ∀ x' ∈ (sh σ').made, x.1 = x'.1 ↔ x.2 = x'.2 := by exact .inl rfl)
    (tagged : ∀ x ∈ (sh σ').tagged, x ∈ (sh σ).tagged ∨ TagOk g s σ' x := by exact fun _ m => .inl m)
    (fell : part (sh σ') = part (sh σ) ∨ Fell k s σ' := by exact .inl rfl)
    (x0 : x ≠ .seed ∧ x ≠ .nonce ∧ ∀ n b y, x ≠ .commitHash n b y := by simp) : Still k g s σ σ' := by
  obtain ⟨z, b, c, e, f, n, o, w⟩ := still_sec i d x0
  exact still_of i h z b c (i.1.grow h ⟨bad, n⟩ hashes (kems := kems) (edges := edges) (opened := opened) (tagged := tagged)
    (names := names.imp (⟨·, f⟩) fun u => ⟨f ▸ u, fun c m => (i.1.names.2 c (f ▸ m)).trans_le h.names.length_le⟩)
    (firsts := fun _ m => .inl (b ▸ m)) (seconds := fun _ m => .inl (c ▸ m)) (zero := .inl (by unfold wd; rw [z]))
    (fell := fell.imp_left fun p => ⟨rfl, congrArg (·.fallen) z, p, f, o, w, fun _ m => m⟩)
    (pads := fun _ m => .inl (note_pads d rfl ▸ m)) (seals := fun _ m => .inl (note_seals d (by simp) ▸ m))
    (sealed := fun _ m => .inl (note_seals d (by simp) ▸ m))) w (note_pads d rfl) (note_seals d (by simp))
theorem ok_source (i : Inv k g s σ) (h : Party G) : Ok k g (down (.sec (.source h))) s σ fun _ s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ sh σ' = { sh σ with owner := some h } ∧ lg σ' = lg σ ∧ σ'.2.seen = σ.2.seen ∧ σ'.2.seeded = σ.2.seeded := ok_down fun y σ' d _ => by
  obtain ⟨z, a1, a3⟩ := d.1
  have e := still_sec i d
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3
  exact ⟨rfl, sec_still i d (sec_grows i d) i.1.calm.1, rfl, rfl, e.2.2.2.1, e.2.2.2.2.1⟩
theorem ok_hash (w : String) (p : List Bytes) (i : Inv k g s σ) : Ok k g (Hash w p) s σ fun y s' σ' =>
    s' = s ∧ Still k g s σ σ' ∧ sh σ' = sh σ ∧ Hashed σ' w p y ∧ y.length = 64 := ok_down fun y σ' d _ => by
  obtain ⟨z, ⟨a1, a2⟩, a3⟩ := d.1
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3
  have h := sec_grows i d (List.subset_append_left ..)
  refine ⟨rfl, sec_still i d h i.1.calm.1 fun x m => (List.mem_append.1 m).imp_right fun m => ?_, rfl,
    List.mem_append_right _ (List.mem_singleton_self _), by simp [a2]⟩
  obtain rfl := List.mem_singleton.1 m; exact a2
theorem ok_tag {n y} (i : Inv k g s σ) (t : ∀ c, (sh σ).pairs.getD n (.inr []) = .inl c → TagOk g s σ (c, encode y)) :
    Ok k g (down (.sec (.tag n y))) s σ fun _ s' σ' => s' = s ∧ Still k g s σ σ' := ok_down fun r σ' d _ => by
  obtain ⟨z, a1, a3⟩ := d.1
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3
  have h := sec_grows i d
  refine ⟨rfl, sec_still i d h i.1.calm.1 (tagged := fun x m => (List.mem_append.1 m).imp_right fun m => ?_)⟩
  obtain ⟨c', m', rfl⟩ := List.mem_map.1 m
  exact (t c' (Sum.getLeft?_eq_some_iff.1 (by simpa using m'))).mono h
theorem calm_open (i : Inv k g s σ) {b y} (o : ∀ c, b = .inl c → c ∉ (sh σ).shownKems → (c, encode y) ∉ (sh σ).edges.map (·.1)) :
    ((lg σ).open (sh σ) b y).bad = false ∧ ((lg σ).open (sh σ) b y).hashes = (lg σ).hashes ∧ ((lg σ).open (sh σ) b y).tried = (lg σ).tried ∧
      ∀ p ∈ ((lg σ).open (sh σ) b y).opened, p ∈ (lg σ).opened ∨ ∃ c, b = .inl c ∧ p = (c, encode y) := by
  rcases b with c | b
  · by_cases n : c ∈ (sh σ).shownKems
    · have e : (lg σ).open (sh σ) (.inl c) y = lg σ := by simp [Log.open, Option.filter, n]
      rw [e]; exact ⟨i.1.calm.1, rfl, rfl, fun _ m => .inl m⟩
    · have := o c rfl n
      have e : (Sum.inl c : ℕ ⊕ Bytes).getLeft?.filter (· ∉ (sh σ).shownKems) = some c := by simp [n]
      unfold Log.open; rw [e]
      refine ⟨?_, rfl, rfl, fun p m => (List.mem_append.1 m).imp_right fun m => ⟨c, rfl, List.mem_singleton.1 m⟩⟩
      simp only [Option.elim, i.1.calm.1, decide_eq_false this, Bool.and_false, Bool.or_false]
  · exact ⟨i.1.calm.1, rfl, rfl, fun _ m => .inl m⟩
theorem try_grows (l : Log) (b : ℕ ⊕ Bytes) (h : Party G) (ct : Bytes) : l.tried ⊆ (l.try b h ct).tried := by
  unfold Log.try; split_ifs; exacts [List.subset_append_left .., fun _ m => m]
theorem ok_outside (oc : OpenCalm) (ok : k.Ok) {h ct y} (i : Inv k g s σ) (o : ∀ c, OpenOut s σ (c, encode y)) :
    Ok k g (down (.sec (.outside h ct y))) s σ fun _ s' σ' => s' = s ∧ Still k g s σ σ' := ok_assume fun x => ok_down fun r σ' d _ => by
  obtain ⟨z, a1, a3⟩ := d.1
  obtain ⟨u1, u2, u4, u3⟩ := calm_open i (b := (sh σ).dec k h ct) (y := y) fun c _ n => oc G k g s σ ok i.1 x _ (o c) n
  rcases σ' with ⟨⟨z', s', l'⟩, μ⟩; obtain rfl := z; obtain rfl := a1; obtain rfl := a3
  have h' := sec_grows i d (fun _ m => u2 ▸ m) (tried := fun _ m => try_grows _ _ _ _ (u4 ▸ m))
  exact ⟨rfl, sec_still i d h' u1 (fun _ m => .inl (u2 ▸ m)) (opened := fun p m => (u3 p m).imp_right fun ⟨c, _, e⟩ => e ▸ .inl ((o c).mono h'))⟩
end MoulinHelped.Adaptive.OnBytes.Linking.Keep
