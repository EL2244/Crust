# The interactive map

[index.html](index.html) is a single-page view of the design space. Because its data is embedded in the page, it can be opened from a local file and makes no network requests. Since GitHub shows the file as source, viewing the page requires downloading the note's folder and opening the file in a browser. A text version of the same map is in [map.md](../map.md).

When a need is stated in the sentence at the top, the page shows which designs satisfy it, which bounds obstruct it and what would become possible with one step less. For each main design, a card lists its price in every cell, its catch and its links, together with the assumptions, loss and margin taken from the tables of the [security analyses](../security/README.md). For an idea, the page gives a name, a place and a note.

## Data and rebuilding

[data.json](data.json) holds the questions, cells, schemes, bounds and frontiers, with each formula typeset once. [costs.mjs](costs.mjs) updates the measured costs in it from the [benchmarks](../benchmarks/README.md), [cards.mjs](cards.mjs) copies in the rows of the security tables, and only a new formula needs [`npm install`](package.json). The scripts need Node 22.12 or later. Finally, [build.py](build.py) combines [src](src) with the data to produce the page:

    node costs.mjs
    node cards.mjs
    python3 build.py
