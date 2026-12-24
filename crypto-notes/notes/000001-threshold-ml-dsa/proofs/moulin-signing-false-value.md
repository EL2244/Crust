# Moulin: what the accept bit and the response show without their rule

The [signing layer](../specs/moulin-signing.md#9-what-a-protocol-must-guarantee) of Moulin includes a rule that governs what may be opened. The accept bit $`b`$ may be opened only on the true $`\mathbf{W}`$ and $`v`$, and the response $`\mathbf{z}`$ only when $`b = 1`$. Each half of the rule is dropped separately below, and what is then revealed shows what that half prevents.

Suppose a corrupt coordinator can have the bit opened on a value it picks. The bit then depends on $`\Gamma`$, the key's autocorrelation, which is unknown to any simulator. Lemma 1 proves this for normal $`\theta`$ and exponential noise. On the set *small*, a regression over roughly $`2^{57}`$ attempts is estimated to round the coefficients of $`\Gamma'`$ to integers. That exposes the autocorrelation. It does not expose the key.

If rejected responses are also opened, and $`\mathbf{w}`$ is opened in full, as in majority Moulin, least squares recovers $`\mathbf{s}_2`$ and then $`\mathbf{s}_1`$ from it. The estimated number of responses needed is around $`2^{28}`$. If the bit is opened in addition, around $`2^{25}`$ rejected ones suffice, a figure scaled from runs at narrower widths.

Sections 1, 2, 3.2 and 4.2 to 7 of the [specification](../specs/moulin-signing.md) underlie this file and should be read before it. The figures come from [a script](../code/calc/moulin/false_value.py).

## 1. A bit on a chosen value

Take the set *small* of [the parameters](../specs/moulin-signing.md#2-parameters), and a corrupt coordinator. Put $`\mathsf{U} = 6\sigma_x^2`$, $`\mathsf{t} = \mathsf{U}\theta + E`$ and $`\beta = \lVert\pmb{\nu}\rVert/\sigma_x`$ (not the $`\beta`$ of FIPS 204), so that $`v = \mathsf{t} + r`$ modulo $`P`$ and $`\beta^2 = 4g_1^2(49\Gamma'_0 + 2\sum_{0 \lt j \lt 128}(cc^\ast)_j\Gamma'_j)/\sigma_x^2`$. For any value $`v'`$ let $`b(v')`$ be the sum of the bits $`\mathsf{cell}_j`$ over the cells that $`v'`$ [admits](../specs/moulin-signing.md#72-the-accept-bit). These form a run of 67 or 68 cells, consecutive modulo 120, and $`v' = \mathsf{lo}_j + W_{\mathrm{hi}} - 1`$ admits the run that starts at cell $`j`$. The bit $`b(v')`$ is 1 exactly if $`r`$ lies in this run. $`\Phi`$ and $`\varphi`$ are the distribution function and the density of a standard normal variable.

**Lemma 1.** *Let the coordinator see $`v`$ and return a value $`v'`$, and let $`b(v')`$ open, once for each attempt, while $`\mathbf{z}`$ stays shut. Let $`\theta`$ be normal with mean $`-\beta^2/2`$ and variance $`\beta^2`$, and let $`E`$ have the density $`\mathsf{c}\,e^{-x/\mathsf{U}}/\mathsf{U}`$ on $`[0, \Omega)`$, where $`\mathsf{c} = 1.0096`$ gives mass 1. There are functions $`v'`$, $`h`$ and $`p_1`$ of $`v`$, with $`\lvert h\rvert \lt 0.025`$, such that*

```math
\Pr[b(v') = 1 \mid v] = p_1 + \mathsf{c}\bigl(\Phi(h/\beta + \beta/2) - e^{-h}\Phi(h/\beta - \beta/2)\bigr),
```

*up to terms on $`\lvert\theta\rvert \gt 1`$, which has chance under $`2^{-260}`$ at $`\beta \le B`$. This rises with $`\beta`$ at the rate $`\mathsf{c}\,\varphi(h/\beta + \beta/2)`$.*<sup>proof; figures [computed](../code/calc/moulin/false_value.py)</sup>

*Proof.* Take the cell $`j`$ whose lower end is nearest to $`v`$, put $`h\mathsf{U} = v - \mathsf{lo}_j`$, centred modulo $`P`$, and return $`v' = \mathsf{lo}_j + W_{\mathrm{hi}} - 1`$. For a run of length $`L`$ and $`\lvert\theta\rvert \le 1`$ the bit is 1 exactly if $`\mathsf{t} \le h\mathsf{U}`$ or $`\mathsf{t} \gt h\mathsf{U} - L + P`$. The last value lies between $`2.4\mathsf{U}`$ and $`2.6\mathsf{U}`$, while $`\Omega = 4.65\mathsf{U}`$ and $`P = 5.81\mathsf{U}`$. Since $`r`$ is uniform, $`v`$ is independent of $`\theta`$ and $`E`$. Given $`\theta`$ the second event has chance $`\mathsf{c}(e^{\theta - h + (L - P)/\mathsf{U}} - e^{-\Omega/\mathsf{U}})`$, whose mean reads no $`\beta`$, since $`e^\theta`$ has mean 1. The first has chance $`\mathsf{c}\max(0, 1 - e^{\theta - h})`$. Its mean is the bracket, since the weight $`e^\theta`$ moves the mean of $`\theta`$ to $`\beta^2/2`$. The rate follows from $`e^{-h}\varphi(h/\beta - \beta/2) = \varphi(h/\beta + \beta/2)`$. $`\square`$

With normal $`\theta`$ and the layer's true noise, the rate is between 0.34 and 0.41 at the mean key and below $`10^{-6}`$ on the true window.<sup>[computed](../code/calc/moulin/false_value.py)</sup> Hence bits opened on a chosen value depend on $`\Gamma`$, which is unknown to any simulator. They leak $`\Gamma'`$, but not the key itself. Because Lemma 1 assumes an exponential $`E`$, the rate for the layer's true noise has been computed but not proved.

Regressing the bits on $`cc^\ast`$ recovers $`\Gamma'`$. The regression's standard error drops to the spread over keys after about $`2^{21}`$ attempts for $`\Gamma'_0`$ and about $`2^{27}`$ for the remaining coefficients, and after roughly $`2^{57}`$ it reaches $`1/7`$, the point at which rounding yields the integers.<sup>[estimated](../code/calc/moulin/false_value.py)</sup>

## 2. Responses with no test

Let rejected responses show too, so that $`\mathbf{z}`$ shows whatever $`b`$ is, and let $`\mathbf{w}`$ open whole, as in [majority Moulin](../specs/moulin-majority.md#8-the-online-phase). For $`\mathbf{z}`$ before the offset we have $`\mathbf{w} - \mathbf{A}\mathbf{z} + c\mathbf{t} = \mathbf{y}' + c\mathbf{s}_2`$ modulo $`q`$. With no test $`\mathbf{y}'`$ has mean zero and width $`\sigma' \approx 17{,}400`$, at twice the variance of the set's dither, which [bounds the dithers there](../specs/moulin-majority.md#72-rounding-from-p-to-q). Least squares on $`n`$ responses errs by $`\sigma'/\sqrt{49n}`$, and rounds to $`\mathbf{s}_2`$ at about $`n = 2^{28}`$.<sup>[estimated](../code/calc/moulin/false_value.py)</sup> Where $`b`$ shows too, a rejected response carries 2.4 times the shift, and about $`2^{25}`$ of them serve.<sup>[computed, scaled](../code/calc/security/attacks-moulin-rejected-responses.py)</sup> Then $`\mathbf{A}\mathbf{s}_1 = \mathbf{t} - \mathbf{s}_2`$ gives $`\mathbf{s}_1`$.
